#!/usr/bin/env python3
"""Build the self-contained HTML edition of a volume in this tutorial series.

Usage: python build.py <volume-folder>
Needs: Python 3 with markdown-it-py; Node with the bundled KaTeX 0.16.x files.
"""
from __future__ import annotations

import base64
import html as html_mod
import json
import os
import re
import subprocess
import sys
from pathlib import Path

from markdown_it import MarkdownIt

SHARED = Path(__file__).resolve().parent
KATEX_DIR = SHARED / "katex"
ROOT = SHARED.parent

NODE_CANDIDATES = [
    Path(r"C:\Users\wemai\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\node\bin\node.exe"),
    Path("node"),
]


def find_node() -> str:
    for p in NODE_CANDIDATES:
        if str(p) == "node":
            return "node"
        if p.exists():
            return str(p)
    raise SystemExit("找不到 node.exe")


ENV_OPEN = re.compile(r"^:::(def|ax|prop|thm|lem|cor|ex|rem|proof|note)\s*(.*)$")
ENV_CLOSE = re.compile(r"^:::\s*$")


def protect_math(text: str):
    """Replace $$...$$ and $...$ by placeholders; return text and list of items."""
    items: list[dict] = []

    def add(tex: str, display: bool) -> str:
        items.append({"tex": tex.strip(), "display": display})
        return f"@@MATHX{len(items) - 1:04d}@@"

    # The textbooks use LaTeX's \(...\) and \[...\]; dollar delimiters are accepted too.
    text = re.sub(r"\\\[(.+?)\\\]", lambda m: add(m.group(1), True), text, flags=re.S)
    text = re.sub(r"\\\((.+?)\\\)", lambda m: add(m.group(1), False), text, flags=re.S)
    text = re.sub(r"\$\$(.+?)\$\$", lambda m: add(m.group(1), True), text, flags=re.S)
    text = re.sub(r"(?<!\\)\$(?!\$)([^\n$]+?)(?<!\\)\$", lambda m: add(m.group(1), False), text)
    return text, items


def render_envs(text: str, md: MarkdownIt) -> str:
    """Turn :::def Title ... ::: blocks into semantic HTML wrappers."""
    lines = text.splitlines()
    out: list[str] = []
    i = 0
    while i < len(lines):
        m = ENV_OPEN.match(lines[i])
        if not m:
            j = i
            while j < len(lines) and not ENV_OPEN.match(lines[j]):
                j += 1
            chunk = "\n".join(lines[i:j])
            if chunk.strip():
                out.append(md.render(chunk))
            i = j
            continue
        cls, title = m.group(1), m.group(2).strip()
        j = i + 1
        while j < len(lines) and not ENV_CLOSE.match(lines[j]):
            j += 1
        body = "\n".join(lines[i + 1 : j])
        rendered_body = md.render(body)
        if title:
            safe_title = html_mod.escape(title).replace("&lt;", "&lt;")
            head = f'<div class="env-head">{safe_title}</div>'
        else:
            head = ""
        label = {
            "proof": "事实上", "rem": "注", "note": "说明"
        }.get(cls, "")
        if cls == "proof":
            out.append(f'<div class="proof-block"><span class="proof-label">{label}</span>{rendered_body}</div>')
        else:
            out.append(f'<div class="env {cls}">{head}<div class="env-body">{rendered_body}</div></div>')
        i = j + 1
    return "\n".join(out)


def mark_proof_paragraphs(s: str) -> str:
    # Paragraphs of running prose that start with "事实上" or "证明" get a quiet proof style.
    return re.sub(r"<p>(事实上[，,]|证明[：:])", r'<p class="proof">\1', s)


def build(volume: Path):
    meta = json.loads((volume / "book.json").read_text(encoding="utf-8"))
    src_dir = volume / "src"
    parts = sorted(src_dir.glob("*.md"))
    if not parts:
        raise SystemExit("没有找到 src/*.md")
    md_text = "\n\n".join(p.read_text(encoding="utf-8").rstrip() for p in parts) + "\n"

    # Keep a merged, editable Markdown source next to the deliverables.
    merged_name = meta["basename"] + ".md"
    (volume / merged_name).write_text(md_text, encoding="utf-8")

    protected, math_items = protect_math(md_text)
    md = MarkdownIt("commonmark", {"html": True, "typographer": False, "breaks": False})
    md.enable("table")
    md.enable("strikethrough")
    content = render_envs(protected, md)
    content = mark_proof_paragraphs(content)

    # Render math through Node/KaTeX.
    tmp_in = volume / "_math_in.json"
    tmp_out = volume / "_math_out.json"
    tmp_in.write_text(json.dumps(math_items, ensure_ascii=False), encoding="utf-8")
    node = find_node()
    proc = subprocess.run(
        [node, str(SHARED / "render_math.js"), str(KATEX_DIR / "katex.min.js"), str(tmp_in), str(tmp_out)],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if proc.returncode != 0:
        sys.stderr.write(proc.stderr)
        raise SystemExit("KaTeX 渲染失败")
    rendered_math = json.loads(tmp_out.read_text(encoding="utf-8"))
    tmp_in.unlink(missing_ok=True)
    tmp_out.unlink(missing_ok=True)

    def math_div(m: re.Match) -> str:
        idx = int(m.group(1))
        if math_items[idx]["display"]:
            return f'<div class="math-display">{rendered_math[idx]}</div>'
        return rendered_math[idx]

    # A display placeholder alone in a paragraph becomes a block.
    content = re.sub(r"<p>\s*@@MATHX(\d+)@@\s*</p>", math_div, content)
    content = re.sub(r"@@MATHX(\d+)@@", math_div, content)

    # Give headings stable anchors and collect a table of contents.
    toc: list[tuple[int, str, str]] = []
    counter = {"n": 0}

    def heading_repl(m: re.Match) -> str:
        level = int(m.group(1))
        inner = m.group(2)
        plain = re.sub(r"<[^>]+>", "", inner)
        counter["n"] += 1
        hid = f"sec-{counter['n']}"
        if level <= 2:
            toc.append((level, hid, plain))
        return f'<h{level} id="{hid}">{inner}</h{level}>'

    content = re.sub(r"<h([123])>(.*?)</h\1>", heading_repl, content, flags=re.S)

    toc_lines = ['<nav class="toc" id="toc" aria-label="目录">', '<div class="toc-kicker">CONTENTS</div>', '<h2 class="toc-title">目录</h2>', '<ol class="toc-list">']
    for level, hid, plain in toc:
        cls = "toc-chapter" if level == 1 else "toc-section"
        if level == 1:
            toc_lines.append(f'<li class="{cls}"><a href="#{hid}">{html_mod.escape(plain)}</a></li>')
        else:
            toc_lines.append(f'<li class="{cls}"><a href="#{hid}">{html_mod.escape(plain)}</a></li>')
    toc_lines += ["</ol>", "</nav>"]
    toc_html = "\n".join(toc_lines)

    # Inline the KaTeX CSS, and replace its font URLs with base64 WOFF2 data.
    kcss = (KATEX_DIR / "katex.min.css").read_text(encoding="utf-8")

    def font_repl(m: re.Match) -> str:
        name = m.group(1)
        fp = KATEX_DIR / "fonts" / name
        if not fp.exists():
            return m.group(0)
        data = base64.b64encode(fp.read_bytes()).decode("ascii")
        return f"url(data:font/woff2;base64,{data})"

    kcss = re.sub(r"url\(fonts/([^)]+\.woff2)\)", font_repl, kcss)
    # The non-woff2 fallbacks are unusable in a single file; drop those declarations' extra sources.
    kcss = re.sub(r",url\(fonts/[^)]+\) format\(\"(?:woff|truetype)\"\)", "", kcss)
    katex_css_tag = "<style>\n" + kcss + "\n</style>"

    css = (SHARED / "template.css").read_text(encoding="utf-8")
    template = (SHARED / "template.html").read_text(encoding="utf-8")
    replacements = {
        "{{SERIES}}": html_mod.escape(meta["series"]),
        "{{SERIES_SUB}}": html_mod.escape(meta["series_sub"]),
        "{{TITLE}}": html_mod.escape(meta["title"]),
        "{{TITLE_MAIN}}": html_mod.escape(meta["title_main"]),
        "{{SUBTITLE}}": html_mod.escape(meta["subtitle"]),
        "{{EDITION}}": html_mod.escape(meta["edition"]),
        "{{DATE}}": html_mod.escape(meta["date"]),
        "{{FOOTER}}": html_mod.escape(meta["footer"]),
        "{{DESCRIPTION}}": html_mod.escape(
            f"{meta['series']} · {meta['title']} {meta['title_main']}：{meta['subtitle']}。"
        ),
        "{{KATEX_CSS}}": katex_css_tag,
        "{{CSS}}": "<style>\n" + css + "\n</style>",
        "{{TOC}}": toc_html,
        "{{CONTENT}}": content,
    }
    for k, v in replacements.items():
        template = template.replace(k, v)
    out_name = meta["basename"] + ".html"
    (volume / out_name).write_text(template, encoding="utf-8")

    # A small build report, also used by validation.
    plain_text = re.sub(r"<[^>]+>", "", content)
    cjk = len(re.findall(r"[\u4e00-\u9fff]", plain_text))
    report = {
        "volume": volume.name,
        "parts": [p.name for p in parts],
        "math_formulas": len(math_items),
        "display_formulas": sum(1 for x in math_items if x["display"]),
        "headings": len(toc),
        "cjk_characters": cjk,
        "plain_text_characters": len(re.sub(r"\s+", "", plain_text)),
        "html_bytes": (volume / out_name).stat().st_size,
        "toc_entries": [{"level": l, "id": i, "title": t} for l, i, t in toc],
    }
    (volume / "build-report.json").write_text(json.dumps(report, ensure_ascii=False, indent=2), encoding="utf-8")
    print(json.dumps(report, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    v = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "第一册-集合关系与序"
    build(v)
