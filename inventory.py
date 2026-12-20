"""Hash the staged Git blobs. Verify exact path coverage and a clean checkout."""
from hashlib import sha256
from pathlib import Path
import argparse
import subprocess
import os

ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / 'SHA256SUMS'

def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT)

def inventory():
    entries = []
    for row in git('ls-files', '-s', '-z').split(b'\0'):
        if not row:
            continue
        metadata, filename = row.split(b'\t', 1)
        mode, oid, stage = metadata.split()
        name = filename.decode('utf-8')
        if mode not in (b'100644', b'100755') or stage != b'0' or any(c in name for c in '\\\r\n'):
            raise ValueError('Unsupported or unmerged entry ' + name)
        if name != MANIFEST.name:
            entries.append((filename, oid))
    if not entries:
        raise ValueError('No tracked inputs')
    rows = []
    objects = b''.join(oid + b'\n' for _, oid in entries)
    data = subprocess.check_output(['git', 'cat-file', '--batch'], input=objects, cwd=ROOT)
    pos = 0
    for name, oid in entries:
        end = data.index(b'\n', pos)
        found, kind, size = data[pos:end].split()
        if found != oid or kind != b'blob':
            raise ValueError('Invalid Git object for ' + os.fsdecode(name))
        pos = end + 1
        block = data[pos:pos + int(size)]
        if len(block) != int(size):
            raise ValueError('Truncated Git object')
        rows.append(sha256(block).hexdigest().encode() + b'  ' + name + b'\n')
        pos += len(block) + 1
    return b''.join(rows)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='Regenerate after staging the intended files')
    args = parser.parse_args()
    expected = inventory()
    if args.write:
        MANIFEST.write_bytes(expected)
        print('Wrote', MANIFEST.name, 'from the Git index')
        return
    if git('diff', '--name-only', '--'):
        raise SystemExit('Unstaged tracked edits. Verify in a clean checkout.')
    if git('show', ':' + MANIFEST.name) != expected or MANIFEST.read_bytes().replace(b'\r\n', b'\n') != expected:
        raise SystemExit('Stale SHA256SUMS. Review the changes, then run python3 inventory.py --write and stage SHA256SUMS.')
    print('Verified', len(expected.splitlines()), 'indexed paths and their SHA-256 digests.')

if __name__ == '__main__':
    main()
