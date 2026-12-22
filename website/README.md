# Diamond Dilemma website

[Story and interactive 3D view](https://www.diamonddilemma.com/) · [Solution on Zenodo](https://zenodo.org/records/25483963)

To view the solution offline, open [docs/index.html](../docs/index.html) in a browser.

Run either command from the repository root with Python 3.9 or later.

- Preview the site locally with `python3 -B website/preview.py`.
- Build the site with `python3 -B website/build.py`.

The builder generates the text version from the [piece positions](../solution/board.txt) and the [gold loop](../solution/tour.csv).
