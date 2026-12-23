#!/usr/bin/env bash
set -euo pipefail

# Cross-platform dependency installer for lean-by-crypto-example.
# Works on macOS (including default bash 3.2) and Linux.
# Installs elan (the Lean 4 toolchain manager), which provides `lean` and `lake`.

ELAN_BIN="$HOME/.elan/bin"

if [ -d "$ELAN_BIN" ]; then
    export PATH="$ELAN_BIN:$PATH"
fi

OS="$(uname -s)"
echo "Detected OS: $OS ($(uname -m))"

# Verify prerequisites needed by elan and lake.
for cmd in curl git; do
    if ! command -v "$cmd" >/dev/null 2>&1; then
        echo "ERROR: '$cmd' is required but not installed." >&2
        if [ "$OS" = "Darwin" ]; then
            echo "On macOS, install Xcode Command Line Tools with: xcode-select --install" >&2
        else
            echo "Install it via your package manager (e.g., sudo apt-get install -y $cmd)." >&2
        fi
        exit 1
    fi
done

if command -v elan >/dev/null 2>&1; then
    echo "elan is already installed: $(elan --version)"
else
    echo "Installing elan (Lean 4 toolchain manager)..."
    curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain stable
    export PATH="$ELAN_BIN:$PATH"
fi

mkdir -p "$HOME/.elan/toolchains"

# Ensure a default toolchain is installed on disk (elan-init may defer download until first use).
elan_info="$(elan show 2>&1 || true)"
case "$elan_info" in
    *default*)
        ;;
    *)
        echo "Setting default Lean 4 toolchain to stable..."
        elan default stable
        ;;
esac

echo ""
echo "Installed Lean tools:"
echo "  elan: $(elan --version)"
echo "  lean: $(lean --version)"
echo "  lake: $(lake --version)"

case ":${PATH}:" in
    *":${ELAN_BIN}:"*)
        ;;
    *)
        echo ""
        echo "NOTE: Add elan to your shell PATH if not already configured:"
        echo "  export PATH=\"\$HOME/.elan/bin:\$PATH\""
        ;;
esac

echo ""
echo "All dependencies installed! You can now run ./verify-example.sh"
