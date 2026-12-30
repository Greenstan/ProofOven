Content-Length: 119

{"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"processId": null, "rootUri": null, "capabilities": {}}}Content-Length: 57

{"jsonrpc": "2.0", "method": "initialized", "params": {}}Content-Length: 215

{"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": "file:///demo.oven", "languageId": "oven", "version": 1, "text": "level L1\nfn f(x: Int) -> Int:\n  /* λ */ return x + 1\n"}}}Content-Length: 207

{"jsonrpc": "2.0", "id": 2, "method": "textDocument/inlayHint", "params": {"textDocument": {"uri": "file:///demo.oven"}, "range": {"start": {"line": 0, "character": 0}, "end": {"line": 10, "character": 0}}}}Content-Length: 65

{"jsonrpc": "2.0", "id": 3, "method": "shutdown", "params": null}Content-Length: 52

{"jsonrpc": "2.0", "method": "exit", "params": null}