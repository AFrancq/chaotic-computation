# Unpack an update zip into this repo, then build.
#
#   just unzip                 # newest chaotic-computation*.zip in the repo root
#                              # or ~/Downloads, e.g. "chaotic-computation (3).zip"
#   just unzip path/to/x.zip   # or a specific zip
#
# Safety:
# - never touches .git or .lake, even if the zip contains them
# - only adds and overwrites files; it never deletes project files
# - lists .lean files you have that the zip doesn't, so stale files are visible
# - removes the zip it used, only after everything was copied
unzip zip="":
    #!/usr/bin/env bash
    set -euo pipefail
    shopt -s nullglob
    z="{{zip}}"
    if [ -z "$z" ]; then
      candidates=(./chaotic-computation*.zip "$HOME/Downloads"/chaotic-computation*.zip)
      if [ "${#candidates[@]}" -eq 0 ]; then
        echo "No chaotic-computation*.zip in the repo root or ~/Downloads" >&2
        exit 1
      fi
      z="${candidates[0]}"
      for c in "${candidates[@]}"; do
        if [ "$c" -nt "$z" ]; then z="$c"; fi
      done
    fi
    if [ ! -f "$z" ]; then
      echo "No zip found at $z" >&2
      exit 1
    fi
    echo "Using $z"
    tmp="$(mktemp -d)"
    trap 'rm -rf "$tmp"' EXIT
    unzip -q "$z" -d "$tmp"
    # If the zip has a single top-level folder, use its contents.
    src="$tmp"
    entries=("$tmp"/*)
    if [ "${#entries[@]}" -eq 1 ] && [ -d "${entries[0]}" ]; then
      src="${entries[0]}"
    fi
    # Copy everything except .git and .lake.
    tar -C "$src" --exclude=./.git --exclude=./.lake -cf - . | tar -xf -
    echo "Updated files from $z"
    # Point out .lean files here that the zip doesn't have.
    stale="$(comm -23 \
      <(find ChaoticComputation -name '*.lean' | sort) \
      <(cd "$src" && find ChaoticComputation -name '*.lean' | sort))"
    if [ -n "$stale" ]; then
      echo "These .lean files are not in the zip (left alone; delete if stale):"
      echo "$stale" | sed 's/^/  /'
    fi
    rm -f "$z"
    left=(./chaotic-computation*.zip "$HOME/Downloads"/chaotic-computation*.zip)
    if [ "${#left[@]}" -gt 0 ]; then
      echo "Older update zips still around (safe to delete):"
      printf '  %s\n' "${left[@]}"
    fi
    lake build

# Build the project.
build:
    lake build
