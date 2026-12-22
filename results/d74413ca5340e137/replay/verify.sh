#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
root="$(dirname -- "$here")"
if [[ $# != 1 ]]; then
    printf 'Usage: %s <path-to-pinned-mathlib-checkout>\n' "$0" >&2
    exit 2
fi
mathlib="$(cd -- "$1" && pwd -P)"
rev=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
if [[ $(git -C "$mathlib" rev-parse HEAD) != "$rev" ]]; then
    printf 'Expected mathlib %s\n' "$rev" >&2
    exit 1
fi
cd "$root"
sha256sum --check replay/SHA256SUMS
source "$here/check-lean-axioms.sh"
bash "$here/test-lean-axioms.sh" "$here/check-lean-axioms.sh"
target=erdos963_real128_ordinary_ds7
version=$(lean --version)
if [[ "$version" != *"version 4.36.0,"* || "$version" != *"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"* ]]; then
    printf 'Unexpected Lean toolchain: %s\n' "$version" >&2
    exit 1
fi
libs=$(cd "$mathlib" && lake env printenv LEAN_PATH)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$libs"
while read -r hash src; do
    if [[ "$src" == "proof.lean" ]]; then
        mod=proof
        lean_root="$root"
    else
        mod="HubDep_$hash"
        [[ "$src" == "replay/sources/$mod.lean" ]]
        lean_root="$here/sources"
    fi
    printf 'Compiling %s\n' "$src"
    lean -j2 -s65536 -DmaxHeartbeats=20000000 -DmaxRecDepth=8000 --root="$lean_root" -o "$out/$mod.olean" "$src"
done < "$here/SHA256SUMS"
printf 'import proof\n#print axioms %s\n' "$target" > "$out/AxiomProbe.lean"
if ! lean -j2 --root="$out" "$out/AxiomProbe.lean" > "$out/axioms" 2> "$out/axioms.stderr"; then
    cat -- "$out/axioms" "$out/axioms.stderr" >&2
    exit 1
fi
if [[ -s "$out/axioms.stderr" ]]; then
    cat -- "$out/axioms.stderr" >&2
    exit 1
fi
check_lean_axiom_report "$target" < "$out/axioms"
cat -- "$out/axioms"
sha256sum --check replay/SHA256SUMS
printf 'PASS: all eight certified sources recompiled; exact axiom set and source hashes verified.\n'
