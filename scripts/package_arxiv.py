#!/usr/bin/env python3
"""Package the paper and Lean ancillary source without compiler caches."""

from __future__ import annotations

import argparse
from pathlib import Path
import zipfile


ROOT = Path(__file__).resolve().parents[1]
EXCLUDED_DIRECTORIES = {".git", ".lake", ".toolchain", ".elan", "__pycache__"}
SOURCE_SUFFIXES = {".lean", ".md", ".toml", ".json", ".log", ".py"}


def package(output: Path) -> None:
    entries: list[tuple[str, Path]] = [
        (name, ROOT / "paper" / name)
        for name in ("main.tex", "main.bbl", "references.bib")
    ]
    lean_root = ROOT / "lean"
    for source in sorted(lean_root.rglob("*")):
        relative = source.relative_to(lean_root)
        if not source.is_file() or any(
            part in EXCLUDED_DIRECTORIES for part in relative.parts
        ):
            continue
        if source.suffix in SOURCE_SUFFIXES or source.name == "lean-toolchain":
            entries.append((f"anc/lean/{relative.as_posix()}", source))

    for _, source in entries:
        if not source.is_file():
            raise FileNotFoundError(source)

    output.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(output, "w", compression=zipfile.ZIP_DEFLATED) as archive:
        for name, source in entries:
            info = zipfile.ZipInfo(name, date_time=(2026, 12, 6, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, source.read_bytes())

    print(f"Created {output} ({len(entries)} source files)")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output",
        type=Path,
        default=ROOT / "dist" / "mraf_caterpillars_arxiv_source.zip",
    )
    package(parser.parse_args().output.resolve())


if __name__ == "__main__":
    main()
