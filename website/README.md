# Diamond Dilemma local preview

Open [../docs/index.html](../docs/index.html) directly in a browser. The puzzle, article and fallback diagram work offline. The GitHub link opens an external site.

## Revising the story

Edit [story.md](story.md) as plain text. Put `#` before the story title and `##` before each section heading. Separate paragraphs and headings with blank lines. Start each bullet with `- `. Blank lines between bullets are optional. For links use `[text](https://example.org/)`. Empty sections stay in the draft until you add text. Keep the final `## Code and data` heading for the link in [resources.html](resources.html).

Use `{{piece-52}}` for the nine-piece comparison and `{{unfolded}}` for the full solution diagram. Put each marker on its own line between blank lines. Move the marker to move the figure. Both work offline.

## Live preview

From the repository root, run this command once for an editing session.

```sh
python3 -B website/preview.py
```

Open [the local preview](http://127.0.0.1:8765/) and save `website/story.md` in your editor. The preview refreshes automatically. The server also updates `docs/index.html` if the preview tab is closed. An invalid draft leaves the last successful page intact. Save a correction to resume.

Press Control-C in the terminal running the preview to stop it. This local preview needs only Python 3.9 or later. The server listens on this computer only. Automatic refresh is confined to the preview.

## One-off build

From the repository root, rebuild the page and refresh the browser.

```sh
python3 -B website/build.py
```

The editable page layout is in [template.html](template.html). Changes made directly in `../docs/index.html` will be overwritten. The story title appears under the puzzle name. Paragraphs before the first section heading open the article directly.
