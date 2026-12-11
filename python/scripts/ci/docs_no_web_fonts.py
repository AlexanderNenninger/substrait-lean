"""Keep the docs site's theme from loading a web font (a Quarto pre-render step).

Great Docs themes the site with Bootswatch's Flatly, whose CSS imports Lato
from fonts.googleapis.com, so every page view would send the reader's IP
address to Google. Flatly skips that import when `$web-font-path` is false.
This step sets it in the defaults of the theme file Great Docs copies into the
build directory (`great-docs.scss`), before Quarto compiles the theme. The
site's fonts come from `assets/brand.css`, served by the site itself.

`great-docs.yml` runs it as a `pre_render` script, in the build directory.
"""

from __future__ import annotations

import os
from pathlib import Path

DEFAULTS = "/*-- scss:defaults --*/\n"
NO_WEB_FONT = "$web-font-path: false;\n"


def disable_web_font(text: str) -> str:
    """`text`, a Quarto theme file, with the web font turned off in its defaults."""
    if NO_WEB_FONT in text:
        return text
    if DEFAULTS not in text:
        raise ValueError("the theme file has no `scss:defaults` section")
    return text.replace(DEFAULTS, DEFAULTS + NO_WEB_FONT, 1)


def main() -> None:
    scss = Path(os.environ.get("QUARTO_PROJECT_DIR", ".")) / "great-docs.scss"
    text = scss.read_text(encoding="utf-8")
    scss.write_text(disable_web_font(text), encoding="utf-8")


if __name__ == "__main__":
    main()
