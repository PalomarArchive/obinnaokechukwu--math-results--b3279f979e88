#!/usr/bin/env python3
"""Check Palomar Lean source layout against the Git index, not the worktree."""

import os
from pathlib import PurePosixPath
import re
import subprocess
import sys


def git(*args: str) -> bytes:
    return subprocess.check_output(["git", *args])


def has_module_header(source: str) -> bool:
    """Recognize the initial module token after whitespace and ordinary comments."""
    position = 0
    while True:
        while position < len(source) and source[position] in " \t\r\n":
            position += 1
        if source.startswith("--", position):
            end = source.find("\n", position + 2)
            position = len(source) if end == -1 else end + 1
        elif source.startswith(("/-!", "/--"), position):
            return False  # Lean documentation belongs after the module header.
        elif source.startswith("/-", position):
            depth = 1
            position += 2
            while depth and position < len(source):
                if source.startswith("/-", position):
                    depth += 1
                    position += 2
                elif source.startswith("-/", position):
                    depth -= 1
                    position += 2
                else:
                    position += 1
            if depth:
                return False
        else:
            return re.match(r"module(?=$|[ \t\r\n]|--|/-)", source[position:]) is not None


def layout_errors(name: str, data: bytes) -> list[str]:
    errors = []
    lines = data.count(b"\n") + int(bool(data) and not data.endswith(b"\n"))
    line_limit = 1000 if name == "Challenge.lean" else 10000
    if lines > line_limit:
        errors.append(f"{lines:,} physical lines exceed {line_limit:,}; split or trim the file")
    if name == "Challenge.lean" and len(data) > 100 * 1024:
        errors.append(f"{len(data):,} bytes exceed 100 KiB; shorten the Challenge")
    try:
        source = data.decode("utf-8")
    except UnicodeDecodeError as exc:
        errors.append(f"invalid UTF-8 at byte {exc.start + 1}; save as UTF-8")
    else:
        if name != "lakefile.lean" and not has_module_header(source):
            errors.append("missing initial 'module' header; place it after ordinary comments and before documentation/imports")
    return errors


def main() -> int:
    checked = 0
    failures = 0
    try:
        entries = git("ls-files", "--stage", "-z", "--full-name", "--", ":/").split(b"\0")
        for entry in filter(None, entries):
            metadata, raw_path = entry.split(b"\t", 1)
            mode, oid, stage = metadata.split()
            path = PurePosixPath(os.fsdecode(raw_path))
            if not path.name.endswith(".lean") or ".lake" in path.parts[:-1]:
                continue  # Tracked build/cache artifacts are checked separately.

            if stage != b"0":
                errors = [f"unmerged index entry (stage {stage.decode()}); resolve and git add the file"]
            elif mode == b"120000":
                errors = ["tracked Lean symlink; replace it with a regular source file"]
            elif mode not in (b"100644", b"100755"):
                errors = ["not a regular Lean source file"]
            else:
                checked += 1
                errors = layout_errors(path.name, git("cat-file", "blob", oid.decode()))
            for error in errors:
                print(f"{str(path)!r}: {error} (index)", file=sys.stderr)
                failures += 1
    except (OSError, subprocess.CalledProcessError) as exc:
        print(f"Could not inspect the Git index: {exc}", file=sys.stderr)
        return 2
    if failures:
        print("Fix the reported files and stage them again before rerunning.", file=sys.stderr)
        return 1
    print(f"Lean layout OK: {checked} indexed source files checked.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
