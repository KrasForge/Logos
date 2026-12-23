package system.log

import rego.v1

# Decision logs go to stdout and from there to the log store. Request headers hold bearer
# tokens and cookies, query strings hold OAuth codes, and a share link is itself a credential.
mask contains "/input/attributes/request/http/headers"

mask contains "/input/attributes/request/http/path"

mask contains "/input/attributes/request/http/body"

mask contains "/input/attributes/request/http/raw_body"

mask contains "/input/parsed_query"

mask contains "/input/parsed_body"

mask contains "/input/parsed_path" if input.input.parsed_path[1] in {"s", "public", "plugin-state"}
