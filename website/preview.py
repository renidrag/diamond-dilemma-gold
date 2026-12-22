#!/usr/bin/env python3
"""Rebuild on save and serve the local draft on localhost only."""
import hashlib
import json
import mimetypes
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlsplit

from build import BOARD, FIGURES, ROOT, TOUR, build

DOCS = ROOT.parent / "docs"
SOURCES = [BOARD, TOUR] + [ROOT / name for name in (
    "story.md", "template.html", "resources.html", *FIGURES.values())]
ADDRESS = ("127.0.0.1", 8765)


class Preview(ThreadingHTTPServer):
    stamp = None
    revision = ""
    error = ""

    def service_actions(self):
        # Re-stat file paths so editors can replace the entire file on save.
        try:
            current = tuple((s.st_ino, s.st_size, s.st_mtime_ns)
                            for s in (source.stat() for source in SOURCES))
            if current == self.stamp:
                return
            html = build()
            self.revision = hashlib.sha256(html).hexdigest()
            self.stamp, self.error = current, ""
            print("Preview updated", flush=True)
        except (ValueError, OSError) as exc:
            message = str(exc) if isinstance(exc, ValueError) else "Cannot read or write the draft."
            if message != self.error:
                print(exc, flush=True)
            self.error = message
            self.stamp = None


class Handler(BaseHTTPRequestHandler):
    def do_GET(self):
        if self.headers.get("Host") != "%s:%d" % self.server.server_address:
            return self.send_error(403)
        path = urlsplit(self.path).path
        if path == "/_status":
            data = json.dumps({"revision": self.server.revision, "error": self.server.error})
            return self.respond("application/json", data.encode())
        if path == "/_preview.js":
            return self.respond("text/javascript", (ROOT / "preview.js").read_bytes())
        if path in ("/", "/index.html"):
            # Only the loopback response has a live-reload script.
            revision = self.server.revision
            script = f'<script src="/_preview.js" data-revision="{revision}"></script>'
            page = (DOCS / "index.html").read_bytes()
            return self.respond("text/html; charset=utf-8",
                                page.replace(b"</body>", script.encode() + b"</body>"))
        # No directory listings or access to the source tree.
        parts = path.split("/")
        if len(parts) == 3 and parts[1] in ("assets", "viewer"):
            asset = DOCS / parts[1] / parts[2]
            if (asset.suffix in (".js", ".css", ".svg", ".png", ".webp") and
                    asset.is_file() and asset.resolve().is_relative_to(DOCS.resolve())):
                return self.respond(mimetypes.guess_type(asset.name)[0], asset.read_bytes())
        self.send_error(404)

    def respond(self, mime, body):
        self.send_response(200)
        self.send_header("Content-Type", mime)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("Cross-Origin-Resource-Policy", "same-origin")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, *_):
        pass


if __name__ == "__main__":
    with Preview(ADDRESS, Handler) as server:
        server.service_actions()
        print("Live preview at http://%s:%d/  (Ctrl-C to stop)" % ADDRESS, flush=True)
        try:
            server.serve_forever(poll_interval=0.3)
        except KeyboardInterrupt:
            pass
