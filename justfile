# Unpack an update zip into this repo, then build.
#
#   just unzip                 # uses chaotic-computation.zip in the repo root
#   just unzip path/to/x.zip   # or any other zip
#
# Safety:
# - never touches .git or .lake, even if the zip contains them
# - only adds and overwrites files; it never deletes anything
# - lists .lean files you have that the zip doesn't, so stale files are visible
# - removes the zip only after everything was copied
unzip zip="chaotic-computation.zip":
    #!/usr/bin/env bash
    set -euo pipefail
    if [ ! -f "{{zip}}" ]; then
      echo "No zip found at {{zip}}" >&2
      exit 1
    fi
    tmp="$(mktemp -d)"
    trap 'rm -rf "$tmp"' EXIT
    unzip -q "{{zip}}" -d "$tmp"
    # If the zip has a single top-level folder, use its contents.
    src="$tmp"
    entries=("$tmp"/*)
    if [ "${#entries[@]}" -eq 1 ] && [ -d "${entries[0]}" ]; then
      src="${entries[0]}"
    fi
    # Copy everything except .git and .lake.
    tar -C "$src" --exclude=./.git --exclude=./.lake -cf - . | tar -xf -
    echo "Updated files from {{zip}}"
    # Point out .lean files here that the zip doesn't have.
    stale="$(comm -23 \
      <(find ChaoticComputation -name '*.lean' | sort) \
      <(cd "$src" && find ChaoticComputation -name '*.lean' | sort))"
    if [ -n "$stale" ]; then
      echo "These .lean files are not in the zip (left alone; delete if stale):"
      echo "$stale" | sed 's/^/  /'
    fi
    rm -f "{{zip}}"
    lake build

# Build the project.
build:
    lake build
