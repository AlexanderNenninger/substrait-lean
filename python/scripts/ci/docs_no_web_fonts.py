"""Keep the docs site from loading fonts from a CDN.

The site's fonts come from `assets/brand.css`, served by the site itself. Two
parts of Great Docs would still send each reader's IP address to a font CDN:

- its theme, Bootswatch's Flatly, imports Lato from fonts.googleapis.com.
  Flatly skips that import when `$web-font-path` is false, so before Quarto
  compiles the theme, this script sets it in the defaults of the theme file
  Great Docs copies into the build directory (`great-docs.scss`).
  `great-docs.yml` runs it as a `pre_render` script, in the build directory:

      python scripts/ci/docs_no_web_fonts.py

- every page links Font Awesome's stylesheet, and its fonts, from
  cdnjs.cloudflare.com, though no page uses an icon of it. After the build,
  `poe docs-build` removes that link from every page:

      python scripts/ci/docs_no_web_fonts.py great-docs/_site
"""

from __future__ import annotations

import os
import re
import sys
from pathlib import Path

DEFAULTS = "/*-- scss:defaults --*/\n"
NO_WEB_FONT = "$web-font-path: false;\n"
FONT_AWESOME = re.compile(
    r'<link rel="stylesheet" href="https://cdnjs\.cloudflare\.com/ajax/libs/font-awesome/[^"]*">\n?'
)


def disable_web_font(text: str) -> str:
    """`text`, a Quarto theme file, with the web font turned off in its defaults."""
    if NO_WEB_FONT in text:
        return text
    if DEFAULTS not in text:
        raise ValueError("the theme file has no `scss:defaults` section")
    return text.replace(DEFAULTS, DEFAULTS + NO_WEB_FONT, 1)


def drop_font_awesome(site: Path) -> int:
    """Remove the Font Awesome link from every page under `site`; the number of pages changed."""
    changed = 0
    for page in site.rglob("*.html"):
        text = page.read_text(encoding="utf-8")
        out = FONT_AWESOME.sub("", text)
        if out != text:
            page.write_text(out, encoding="utf-8")
            changed += 1
    return changed


def main() -> None:
    if len(sys.argv) > 1:
        site = Path(sys.argv[1])
        n = drop_font_awesome(site)
        print(f"Font Awesome's CDN link removed from {n} pages")
        return
    scss = Path(os.environ.get("QUARTO_PROJECT_DIR", ".")) / "great-docs.scss"
    text = scss.read_text(encoding="utf-8")
    scss.write_text(disable_web_font(text), encoding="utf-8")


if __name__ == "__main__":
    main()
