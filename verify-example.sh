#!/usr/bin/env bash
set -euo pipefail

# Verify Lean 4 examples in lean-by-crypto-example.
# Compatible with macOS default bash 3.2 and Linux bash.
#
# Usage:
#   ./verify-example.sh                          # Interactive menu
#   ./verify-example.sh <blog> <example>         # By number (e.g. 1 2) or dir name
#   ./verify-example.sh <blog>/<example>         # By relative path
#   ./verify-example.sh --list                   # List all blogs and examples
#   ./verify-example.sh --all                    # Verify all examples

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd -P)"
ELAN_BIN="$HOME/.elan/bin"

if [ -d "$ELAN_BIN" ]; then
    export PATH="$ELAN_BIN:$PATH"
fi

usage() {
    cat <<EOF
Usage:
  $(basename "$0")                      Prompt interactively for a blog and example
  $(basename "$0") <blog> <example>     Verify a specific example (by number or folder name)
  $(basename "$0") <blog>/<example>     Verify a specific example by path
  $(basename "$0") --list               List all available blogs and examples
  $(basename "$0") --all                Verify every example in the repository
  $(basename "$0") -h, --help           Show this help message

Examples:
  $(basename "$0") 1 1
  $(basename "$0") 1-merkle-trees 1-merkle-tree
  $(basename "$0") 1-merkle-trees/1-merkle-tree
EOF
}

require_lean() {
    if ! command -v lake >/dev/null 2>&1 || ! command -v lean >/dev/null 2>&1; then
        echo "ERROR: Lean 4 ('lean' and 'lake') is not installed or not in PATH." >&2
        echo "Run ./install-deps.sh first." >&2
        exit 1
    fi
}

# List numbered directories (e.g., 1-foo, 2-bar) inside $1, sorted numerically by prefix.
list_numbered_dirs() {
    local parent="$1"
    local entry base prefix
    for entry in "$parent"/[0-9]*-*; do
        [ -d "$entry" ] || continue
        base="$(basename "$entry")"
        prefix="${base%%-*}"
        printf '%s\t%s\n' "$prefix" "$base"
    done | sort -n -k1,1 | cut -f2
}

# Print all blogs and their examples in a simple hierarchy.
print_hierarchy() {
    local blogs blog examples ex
    blogs="$(list_numbered_dirs "$SCRIPT_DIR")"
    if [ -z "$blogs" ]; then
        echo "No blog directories found in $SCRIPT_DIR."
        return 1
    fi

    echo "Available blogs and examples:"
    echo ""
    while IFS= read -r blog; do
        [ -n "$blog" ] || continue
        echo "  $blog"
        examples="$(list_numbered_dirs "$SCRIPT_DIR/$blog")"
        if [ -z "$examples" ]; then
            echo "      (no examples yet)"
        else
            while IFS= read -r ex; do
                [ -n "$ex" ] || continue
                echo "      └── $ex"
            done <<EOF
$examples
EOF
        fi
    done <<EOF
$blogs
EOF
}

# Resolve a user selection (number prefix like "1" or exact folder name like "1-merkle-trees")
# among numbered directories under $1.
resolve_dir() {
    local parent="$1"
    local query="$2"
    local dirs candidate prefix
    dirs="$(list_numbered_dirs "$parent")"

    # Strip trailing slash if user passed one.
    query="${query%/}"

    # Exact name match first.
    while IFS= read -r candidate; do
        [ -n "$candidate" ] || continue
        if [ "$candidate" = "$query" ]; then
            printf '%s\n' "$candidate"
            return 0
        fi
    done <<EOF
$dirs
EOF

    # Numeric prefix match (e.g. "1" matches "1-merkle-trees").
    while IFS= read -r candidate; do
        [ -n "$candidate" ] || continue
        prefix="${candidate%%-*}"
        if [ "$prefix" = "$query" ]; then
            printf '%s\n' "$candidate"
            return 0
        fi
    done <<EOF
$dirs
EOF

    return 1
}

verify_dir() {
    local blog="$1"
    local example="$2"
    local target="$SCRIPT_DIR/$blog/$example"

    if [ ! -d "$target" ]; then
        echo "ERROR: Example directory not found: $target" >&2
        return 1
    fi

    echo "========================================"
    echo "Verifying: $blog / $example"
    echo "========================================"

    (
        cd "$target"

        if [ -f "lakefile.toml" ] || [ -f "lakefile.lean" ]; then
            # If this example depends on Mathlib, fetch prebuilt oleans if available.
            if grep -qi "mathlib" lakefile.toml lakefile.lean 2>/dev/null; then
                if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
                    echo "Fetching Mathlib cache..."
                    lake exe cache get || true
                fi
            fi

            local output
            # Capture output while still displaying it, and fail if sorry warnings appear.
            if ! output="$(lake build 2>&1)"; then
                printf '%s\n' "$output"
                echo ""
                echo "FAILED: $blog / $example" >&2
                exit 1
            fi
            printf '%s\n' "$output"

            if printf '%s\n' "$output" | grep -q "declaration uses 'sorry'"; then
                echo ""
                echo "FAILED: $blog / $example still contains 'sorry'!" >&2
                exit 1
            fi
        else
            local lean_files=0
            local f
            for f in *.lean; do
                [ -f "$f" ] || continue
                lean_files=1
                echo "Checking $f..."
                lean -DwarningAsError=true "$f"
            done
            if [ "$lean_files" -eq 0 ]; then
                echo "ERROR: No lakefile or .lean files found in $target" >&2
                exit 1
            fi
        fi
    )

    echo "PASSED: $blog / $example"
    echo ""
}

verify_all() {
    local blogs blog examples ex count=0
    blogs="$(list_numbered_dirs "$SCRIPT_DIR")"
    if [ -z "$blogs" ]; then
        echo "No blog directories found." >&2
        exit 1
    fi

    while IFS= read -r blog; do
        [ -n "$blog" ] || continue
        examples="$(list_numbered_dirs "$SCRIPT_DIR/$blog")"
        while IFS= read -r ex; do
            [ -n "$ex" ] || continue
            verify_dir "$blog" "$ex"
            count=$((count + 1))
        done <<EOF
$examples
EOF
    done <<EOF
$blogs
EOF

    if [ "$count" -eq 0 ]; then
        echo "No examples found to verify." >&2
        exit 1
    fi

    echo "All $count example(s) verified successfully!"
}

interactive_prompt() {
    print_hierarchy
    echo ""

    local blog_input ex_input blog_dir ex_dir
    printf "Enter blog (number or name, or 'blog/example', or 'all'): "
    IFS= read -r blog_input || exit 1

    if [ "$blog_input" = "all" ]; then
        verify_all
        return 0
    fi

    # Allow entering "<blog>/<example>" or "<blog> <example>" on one line.
    case "$blog_input" in
        */*)
            ex_input="${blog_input#*/}"
            blog_input="${blog_input%%/*}"
            ;;
        *" "*)
            ex_input="${blog_input#* }"
            blog_input="${blog_input%% *}"
            ;;
        *)
            ex_input=""
            ;;
    esac

    if ! blog_dir="$(resolve_dir "$SCRIPT_DIR" "$blog_input")"; then
        echo "ERROR: Unknown blog '$blog_input'." >&2
        exit 1
    fi

    if [ -z "$ex_input" ]; then
        local examples ex
        examples="$(list_numbered_dirs "$SCRIPT_DIR/$blog_dir")"
        if [ -z "$examples" ]; then
            echo "ERROR: No examples found under '$blog_dir'." >&2
            exit 1
        fi
        echo ""
        echo "Examples in $blog_dir:"
        while IFS= read -r ex; do
            [ -n "$ex" ] || continue
            echo "  - $ex"
        done <<EOF
$examples
EOF
        echo ""
        printf "Enter example (number or name): "
        IFS= read -r ex_input || exit 1
    fi

    if ! ex_dir="$(resolve_dir "$SCRIPT_DIR/$blog_dir" "$ex_input")"; then
        echo "ERROR: Unknown example '$ex_input' in '$blog_dir'." >&2
        exit 1
    fi

    echo ""
    verify_dir "$blog_dir" "$ex_dir"
}

main() {
    case "${1:-}" in
        -h|--help)
            usage
            exit 0
            ;;
        --list)
            print_hierarchy
            exit 0
            ;;
        --all|all)
            require_lean
            verify_all
            exit 0
            ;;
    esac

    require_lean

    if [ "$#" -eq 0 ]; then
        interactive_prompt
    elif [ "$#" -eq 1 ]; then
        case "$1" in
            */*)
                local raw_blog="${1%%/*}"
                local raw_ex="${1#*/}"
                local blog_dir ex_dir
                blog_dir="$(resolve_dir "$SCRIPT_DIR" "$raw_blog")" || {
                    echo "ERROR: Unknown blog '$raw_blog'." >&2
                    exit 1
                }
                ex_dir="$(resolve_dir "$SCRIPT_DIR/$blog_dir" "$raw_ex")" || {
                    echo "ERROR: Unknown example '$raw_ex' in '$blog_dir'." >&2
                    exit 1
                }
                verify_dir "$blog_dir" "$ex_dir"
                ;;
            *)
                echo "ERROR: Expected '<blog> <example>' or '<blog>/<example>'." >&2
                echo "" >&2
                usage >&2
                exit 1
                ;;
        esac
    elif [ "$#" -eq 2 ]; then
        local blog_dir ex_dir
        blog_dir="$(resolve_dir "$SCRIPT_DIR" "$1")" || {
            echo "ERROR: Unknown blog '$1'." >&2
            exit 1
        }
        ex_dir="$(resolve_dir "$SCRIPT_DIR/$blog_dir" "$2")" || {
            echo "ERROR: Unknown example '$2' in '$blog_dir'." >&2
            exit 1
        }
        verify_dir "$blog_dir" "$ex_dir"
    else
        echo "ERROR: Too many arguments." >&2
        usage >&2
        exit 1
    fi
}

main "$@"
