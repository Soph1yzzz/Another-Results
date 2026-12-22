# Validate stdout of one successful and dedicated Lean "#print axioms" probe.
check_lean_axiom_report() (
    local target=$1 report='' status=0 ax
    local prefix="'$target' depends on axioms: [" suffix=$']\n'
    local grammar='^([A-Za-z0-9_.]+), ([A-Za-z0-9_.]+), ([A-Za-z0-9_.]+)$'
    export LC_ALL=C
    # Read to end without dropping final LF. A NUL makes read succeed, so reject it.
    IFS= read -r -d '' report || status=$?
    if [[ $status != 1 || $report != "$prefix"*"$suffix" ]]; then
        printf 'FAIL: expected exactly one Lean axiom report for %s\n' "$target" >&2
        return 1
    fi
    report=${report#"$prefix"}
    report=${report%"$suffix"}
    if ! [[ $report =~ $grammar ]]; then
        printf 'FAIL: malformed Lean axiom list for %s\n' "$target" >&2
        return 1
    fi
    local a=${BASH_REMATCH[1]} b=${BASH_REMATCH[2]} c=${BASH_REMATCH[3]}
    if [[ $a == "$b" || $a == "$c" || $b == "$c" ]]; then
        printf 'FAIL: duplicate Lean axiom for %s\n' "$target" >&2
        return 1
    fi
    for ax in "$a" "$b" "$c"; do
        case "$ax" in
            propext|Classical.choice|Quot.sound) ;;
            *)
                printf 'FAIL: unexpected Lean axiom %s for %s\n' "$ax" "$target" >&2
                return 1
                ;;
        esac
    done
)
