package envoy.authz

import rego.v1

# Edge authorization for Modulo behind Envoy (ext_authz). Envoy Gateway cannot hand the payload
# its jwt_authn filter verified to ext_authz, so this policy verifies the bearer token itself:
# signature against Authelia's keys, issuer, audience and expiry. Claims exist only when all
# of that holds. No other request header is ever a source of identity.

default allow := false

allow if {
	clean_path
	public_route
}

allow if {
	clean_path
	preflight
}

allow if {
	clean_path
	permitted(roles)
}

http_request := input.attributes.request.http

method := http_request.method

# Decoded path segments without the query string, computed by the opa-envoy plugin. Comparing
# segments instead of the raw path keeps "?", "%61" and friends from dodging a rule.
path := input.parsed_path

# The servlet container drops ";params" and resolves dot segments, so such a path could mean
# something else to the backend than to this policy.
clean_path if {
	count(path) > 0
	not unclean_segment
}

unclean_segment if {
	some segment in path
	regex.match(`[;\\\x00-\x1f]|^\.{1,2}$`, segment)
}

unclean_segment if {
	some i, segment in path
	segment == ""
	i < count(path) - 1
}

starts_with(prefix) if array.slice(path, 0, count(prefix)) == prefix

# Routes that carry their own credential or none (SecurityConfig.PUBLIC_ROUTES in Modulo).
# Its actuator and API documentation routes stay closed at the edge.
public_prefixes := {
	["api", "health"],
	["api", "simple-health"],
	["api", "s"],
	["api", "plugin-state", "callback"],
	["api", "public"],
	["api", "taxii2"],
	["ws"],
}

public_route if {
	some prefix in public_prefixes
	starts_with(prefix)
}

# The Android app calls the API from another origin; browsers send no token with a preflight.
preflight if {
	method == "OPTIONS"
	http_request.headers.origin
	http_request.headers["access-control-request-method"]
}

# Only the admin role may use these; the first three match @PreAuthorize("hasRole('ADMIN')").
admin_prefixes := {
	["api", "plugins"],
	["api", "marketplace", "trust", "publishers"],
	["api", "security"],
	["api", "admin"],
	["api", "actuator"],
}

# Controllers of their own below /api/plugins, open to every signed-in user.
shared_plugin_prefixes := {
	["api", "plugins", "submissions"],
	["api", "plugins", "calendar-task-manager"],
}

admin_route if {
	some prefix in admin_prefixes
	starts_with(prefix)
	not shared_plugin_route
}

shared_plugin_route if {
	some prefix in shared_plugin_prefixes
	starts_with(prefix)
}

# Groups of the account (infrastructure/30-identity-gateway/authelia).
permitted(granted) if "admin" in granted

permitted(granted) if {
	"editor" in granted
	not admin_route
}

permitted(granted) if {
	"viewer" in granted
	method in {"GET", "HEAD"}
	not admin_route
}

permitted(granted) if {
	some role in {"plugin-developer", "plugin-reviewer"}
	role in granted
	starts_with(["api", "plugins", "submissions"])
}

roles contains role if some role in claims.groups

# The release gate signs in as itself, not as a person, and Authelia gives such a token no groups.
roles contains "editor" if claims.client_id == data.edge.release_gate

claims := payload if {
	[_, token] := regex.find_all_string_submatch_n(`^[Bb]earer ([A-Za-z0-9_-]+\.[A-Za-z0-9_-]+\.[A-Za-z0-9_-]+)$`, http_request.headers.authorization, 1)[0]
	[valid, _, payload] := io.jwt.decode_verify(token, {
		"cert": signing_keys,
		"alg": "RS256",
		"iss": data.edge.issuer,
		"aud": data.edge.audience,
	})
	valid
	is_number(payload.exp) # decode_verify accepts a token that never expires
}

# Fetched from the fixed address in data.json, never from anything in the request. When
# Authelia does not answer there are no keys, so no token is accepted.
signing_keys := json.marshal({"keys": keys}) if {
	response := http.send({
		"method": "GET",
		"url": data.edge.jwks_url,
		"timeout": "2s",
		"raise_error": false,
		"force_json_decode": true,
		"force_cache": true,
		"force_cache_duration_seconds": 300,
	})
	response.status_code == 200
	keys := [key | some key in response.body.keys; key.kty == "RSA"; key.use == "sig"]
	count(keys) > 0
}

problem(status, title, detail, headers) := {
	"allowed": false,
	"http_status": status,
	"headers": object.union({"content-type": "application/problem+json"}, headers),
	"body": json.marshal({"title": title, "status": status, "detail": detail}),
}

# What the opa-envoy plugin returns to Envoy (config.yaml: path envoy/authz/decision).
decision := {"allowed": true} if allow

decision := problem(403, "Forbidden", "Insufficient permissions for this resource", {}) if {
	not allow
	claims
}

decision := problem(401, "Unauthorized", "Authentication token is missing or invalid", {"www-authenticate": "Bearer"}) if {
	not allow
	not claims
}
