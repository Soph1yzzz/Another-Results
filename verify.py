"""Check the archive's contents without executing any research code."""
import hashlib
import json
import re
from pathlib import Path

base = Path(__file__).resolve().parent
index = json.loads((base/"index.json").read_bytes())
ids = {r["id"] for r in index}
if len(ids) != len(index) or ids != {p.name for p in (base/"results").iterdir()}:
    raise SystemExit("Directory/index mismatch")
for row in index:
    key = row["id"]
    if not re.fullmatch("[0-9a-f]{16}",key):
        raise SystemExit("Invalid identifier")
    root = base/"results"/key
    files = list(root.rglob("*"))
    if root.is_symlink() or any(p.is_symlink() for p in files):
        raise SystemExit("Links are not part of this snapshot")
    data = {p.relative_to(root).as_posix(): p.read_bytes() for p in files if p.is_file()}
    meta = json.loads(data.pop("manifest.json"))
    actual = {name:hashlib.sha256(value).hexdigest() for name,value in data.items()}
    if actual != meta["files"]:
        raise SystemExit("File digest mismatch in "+key)
    cert = json.loads(data["certification.json"])
    expected = dict(id=cert["binding_hash"][:16],title=json.loads(data["theorem.json"])["title"],
                    novelty=json.loads(data["novelty.json"])["classification"],
                    review=json.loads(data["novelty.json"])["status"],
                    has_dependency_pins=any(json.loads(data["dependencies.json"]).values()),
                    omitted_attachments=len(meta["omitted_attachments"]))
    if (row != expected or cert["status"] != "FORMALLY_CERTIFIED" or cert["policy_version"] != 4
            or cert["signature_checked_by_core"] is not True):
        raise SystemExit("Metadata mismatch in "+key)
print(len(ids), "packages match the local manifests and index. No independent proof or signature verification.")

# An external supplement preserves the byte-for-byte original export.
import gzip

source = base / "results" / "127320d95c3fce9f" / "manifest.json"
omitted = json.loads(source.read_bytes())["omitted_attachments"]
expected_hashes = [x["sha256"] for x in omitted if x["kind"] == "CERTIFICATE"]
blob = (base / "supplements" / "odd19_certificate.json.gz").read_bytes()
if expected_hashes != [hashlib.sha256(blob).hexdigest()]:
    raise SystemExit("Odd19 certificate digest mismatch")
cert = json.loads(gzip.decompress(blob))
if (len(cert["columns"]), len(cert["clauses"]), len(cert["nodes"]),
        sum("leaf" in node for _, node in cert["nodes"])) != (19, 122, 2127, 1997):
    raise SystemExit("Odd19 certificate structure mismatch")
print("Odd19 supplement matches the original certificate digest and structural counts.")
