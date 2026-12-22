set -euo pipefail
source "$1"
target=erdos963_real128_ordinary_ds7
allowed='propext, Classical.choice, Quot.sound'
printf -v line "'%s' depends on axioms: [%s]" "$target" "$allowed"
pass=0 rejected=0
expect_list() {
    printf "'%s' depends on axioms: [%s]\n" "$target" "$1" |
        check_lean_axiom_report "$target"
    pass=$((pass+1))
}
reject() {
    local label=$1
    shift
    if printf "$@" | check_lean_axiom_report "$target" 2>/dev/null; then
        printf 'Expected failure for %s\n' "$label" >&2
        exit 1
    fi
    rejected=$((rejected+1))
}
expect_list 'propext, Classical.choice, Quot.sound'
expect_list 'propext, Quot.sound, Classical.choice'
expect_list 'Classical.choice, propext, Quot.sound'
expect_list 'Classical.choice, Quot.sound, propext'
expect_list 'Quot.sound, propext, Classical.choice'
expect_list 'Quot.sound, Classical.choice, propext'
reject absent '%s' ''
reject wrong-target "'%s' depends on axioms: [%s]\n" other "$allowed"
reject wrong-namespace "'%s' depends on axioms: [%s]\n" "X.$target" "$allowed"
reject missing-axiom "'%s' depends on axioms: [%s]\n" "$target" 'propext, Classical.choice'
reject no-axioms "'%s' does not depend on any axioms\n" "$target"
reject empty-list "'%s' depends on axioms: []\n" "$target"
reject unknown-replacement "'%s' depends on axioms: [%s]\n" "$target" 'propext, Classical.choice, Other.axiom'
reject unknown-extra "'%s' depends on axioms: [%s, Other.axiom]\n" "$target" "$allowed"
reject sorryAx "'%s' depends on axioms: [%s]\n" "$target" 'propext, Classical.choice, sorryAx'
reject duplicate "'%s' depends on axioms: [%s]\n" "$target" 'propext, Classical.choice, Classical.choice'
reject duplicate-extra "'%s' depends on axioms: [%s, Quot.sound]\n" "$target" "$allowed"
reject invalid-list "'%s' depends on axioms: {%s}\n" "$target" "$allowed"
reject missing-comma "'%s' depends on axioms: [%s]\n" "$target" 'propext Classical.choice, Quot.sound'
reject double-comma "'%s' depends on axioms: [%s]\n" "$target" 'propext,, Classical.choice, Quot.sound'
reject report-repeated '%s\n%s\n' "$line" "$line"
reject other-report-after '%s\n%s\n' "$line" "'another' depends on axioms: [$allowed]"
reject extra-prefix '%s\n%s\n' 'unexpected Lean output' "$line"
reject extra-suffix '%s\n%s\n' "$line" 'unexpected Lean output'
reject logging-prefix 'Probe.lean:2:0: info: %s\n' "$line"
reject blank-record '%s\n\n' "$line"
reject trailing-space '%s \n' "$line"
reject report-crlf '%s\r\n' "$line"
reject truncated-no-lf '%s' "$line"
reject embedded-nul '%s\000%s\n' "${line%]*}" ']'
reject nul-after-report '%s\n\000extra\n' "$line"
printf 'PASS: %d exact unordered reports; %d rejected malformed/extra reports.\n' "$pass" "$rejected"
