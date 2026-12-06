from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent


def find_binary() -> list[str]:
    for name in ("dnscompress", "dnscompress.exe"):
        candidate = ROOT / ".lake" / "build" / "bin" / name
        if candidate.is_file():
            return [str(candidate)]
    return ["lake", "exe", "dnscompress"]


def run_cli_stdin(args: list[str], stdin_text: str) -> str:
    cmd = find_binary() + args
    proc = subprocess.run(
        cmd,
        input=stdin_text,
        text=True,
        capture_output=True,
        cwd=ROOT,
        check=False,
    )
    if proc.returncode != 0:
        print(f"CLI failed ({proc.returncode}): {proc.stderr}", file=sys.stderr)
        sys.exit(1)
    return proc.stdout


def to_hex(data: bytes) -> str:
    return data.hex()
