#!/usr/bin/env python3
"""Regenerate the static page. The story supports headings, paragraphs, bullet lists and web links."""
from html import escape
from pathlib import Path
import re
import unicodedata

ROOT = Path(__file__).resolve().parent
FIGURES = {"{{piece-52}}": "piece-52.html", "{{unfolded}}": "unfolded.html"}


def slug(name):
    text = unicodedata.normalize("NFKD", name).encode("ascii", "ignore").decode()
    return re.sub(r"[^a-z0-9]+", "-", text.lower()).strip("-")


def inline(text):
    """Allow simple Markdown web links, escaping the label, URL and surrounding prose."""
    return re.sub(r"\[([^\]\n]+)\]\((https?://[^\s()]+)\)", r'<a href="\2">\1</a>', escape(text))


def render_blocks(blocks):
    """Group successive bullets even when the author leaves blank lines between items."""
    in_list = False
    for text in blocks:
        bullet = re.match(r"^-[ \t]+", text)
        if bullet:
            if not in_list:
                yield "<ul>"
                in_list = True
            yield f"<li>{inline(text[bullet.end():])}</li>"
        else:
            if in_list:
                yield "</ul>"
                in_list = False
            if text in FIGURES:
                yield (ROOT / FIGURES[text]).read_text(encoding="utf-8").strip()
            else:
                yield f"<p>{inline(text)}</p>"
    if in_list:
        yield "</ul>"


def make_page(story, template):
    title = ""
    sections = [("", [])]
    for block in re.split(r"\n\s*\n|\n(?=-[ \t]+)", story.strip()):
        block = block.strip()
        if block.startswith("# "):
            title = block[2:]
        elif block.startswith("## "):
            sections.append((block[3:], []))
        else:
            sections[-1][1].append(block)
    if not title:
        raise ValueError("Missing # story title")
    links, article, ids = [], [], set()
    for heading, paragraphs in sections:
        anchor = slug(heading)
        if not paragraphs and anchor != "code-and-data":
            continue
        if not heading:
            article.append('<div class="chapter" id="diamond-dilemma">')
            article.extend(render_blocks(paragraphs))
            article.append("</div>")
            ids.add("diamond-dilemma")
            continue
        if not anchor or anchor in ids:
            raise ValueError("Missing or duplicate heading identifier for " + heading)
        ids.add(anchor)
        links.append(f'<li><a href="#{anchor}">{escape(heading)}</a></li>')
        article.append(f'<section class="chapter" id="{anchor}"><h2>{escape(heading)}</h2>')
        article.extend(render_blocks(paragraphs))
        if anchor == "code-and-data":
            article.append((ROOT / "resources.html").read_text(encoding="utf-8"))
        article.append("</section>")
    if "code-and-data" not in ids:
        raise ValueError("Keep the ## Code and data heading for the GitHub link.")
    values = {"TITLE": escape(title), "CONTENTS": "\n".join(links),
              "STORY": "\n".join(article)}
    return re.sub(r"<!-- ([A-Z]+) -->", lambda m: values[m[1]], template)


def build():
    html = make_page((ROOT / "story.md").read_text(encoding="utf-8"),
                     (ROOT / "template.html").read_text(encoding="utf-8"))
    index = ROOT.parent / "docs" / "index.html"
    encoded = html.encode("utf-8")
    if not index.exists() or index.read_bytes() != encoded:
        # Swap a complete page into place so a browser never sees a partial write.
        from tempfile import NamedTemporaryFile
        with NamedTemporaryFile(dir=index.parent, mode="wb", delete=False) as f:
            pending = Path(f.name)
            f.write(encoded)
        try:
            pending.chmod(0o644)
            pending.replace(index)
        finally:
            pending.unlink(missing_ok=True)
    return encoded


if __name__ == "__main__":
    build()
    print("Rebuilt docs/index.html")
