#!/usr/bin/env python3
"""Structural and typographic checks for a built volume."""
from __future__ import annotations

import json
import re
import sys
from collections import defaultdict
from pathlib import Path

from lxml import html as LH


def main(volume: Path):
    errors: list[str] = []
    warnings: list[str] = []
    report = json.loads((volume / "build-report.json").read_text(encoding="utf-8"))
    srcs = sorted((volume / "src").glob("*.md"))
    text = "\n\n".join(p.read_text(encoding="utf-8") for p in srcs)

    # 1. Shared-number theorem counters must increment by one inside each section.
    envs = re.findall(r"(?m)^:::(def|ax|prop|thm|lem|cor|ex|rem|note)\s+(.+)$", text)
    numbers = []
    for cls, title in envs:
        m = re.search(r"(\d+)\.(\d+)\.(\d+)", title)
        if m:
            numbers.append((int(m.group(1)), int(m.group(2)), int(m.group(3)), title))
        elif cls != "note":
            warnings.append(f"环境标题无编号：{title}")
    groups: dict[tuple[int, int], list[tuple[int, str]]] = defaultdict(list)
    for ch, sec, num, title in numbers:
        groups[(ch, sec)].append((num, title))
    for key, items in sorted(groups.items()):
        nums = [n for n, _ in items]
        expected = list(range(1, len(nums) + 1))
        if nums != expected:
            errors.append(f"{key} 编号不连续：{nums}，应为 {expected}")

    # 2. HTML parses and local anchors resolve.
    meta = json.loads((volume / "book.json").read_text(encoding="utf-8"))
    html_path = volume / (meta["basename"] + ".html")
    doc = LH.fromstring(html_path.read_text(encoding="utf-8"))
    ids = doc.xpath("//*[@id]/@id")
    if len(ids) != len(set(ids)):
        dup = [x for x in set(ids) if ids.count(x) > 1]
        errors.append(f"重复 id：{dup}")
    hrefs = doc.xpath("//a[@href]/@href")
    for h in hrefs:
        if h.startswith("#") and h[1:] not in ids:
            errors.append(f"目录/正文锚点缺失：{h}")
    for el in doc.xpath("//script|//style"):
        el.drop_tree()
    for el in doc.xpath("//*[contains(concat(' ',normalize-space(@class),' '),' katex-mathml ')]"):
        el.drop_tree()
    visible = " ".join(doc.text_content().split())
    for pat in ["@@MATHX", "\\(", "\\)", "\\[", "\\]", ":::", "**"]:
        if pat in visible:
            warnings.append(f"可见文本中发现未处理的标记：{pat!r}")
    if "data:font/woff2" not in html_path.read_text(encoding="utf-8"):
        errors.append("KaTeX 字体未内嵌")
    if "http://" in html_path.read_text(encoding="utf-8") or "https://" in html_path.read_text(encoding="utf-8"):
        # Only check external resource-bearing attributes, not text mentions.
        ext = doc.xpath("//*[starts-with(@src,'http') or starts-with(@href,'http')]/@src | //*[starts-with(@src,'http') or starts-with(@href,'http')]/@href")
        if ext:
            errors.append(f"HTML 含外部资源：{ext}")
    cjk_visible = len(re.findall(r"[\u4e00-\u9fff]", visible))
    nonspace_visible = len(re.sub(r"\s", "", visible))
    result = {
        "numbered_environments": len(numbers),
        "sections_with_numbers": len(groups),
        "ids": len(ids),
        "links": len(hrefs),
        "visible_cjk": cjk_visible,
        "visible_nonspace_chars": nonspace_visible,
        "math_formulas": report["math_formulas"],
        "errors": errors,
        "warnings": warnings,
    }
    (volume / "validation.json").write_text(json.dumps(result, ensure_ascii=False, indent=2), encoding="utf-8")
    print("validation: errors=%d warnings=%d visible_cjk=%d" % (len(errors), len(warnings), cjk_visible))
    if errors:
        raise SystemExit(1)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path.cwd())
