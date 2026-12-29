#!/usr/bin/env bash
set -eu
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
flags=(-std=c++20 -O0 -DOSTIM_PENGVIN -Ipengvin/compat -Ipengvin/include -Isdk -Isrc)
g++ "${flags[@]}" -c pengvin/pengvin_host.cpp -o "$tmp/host.o"
for name in test_impact_sync test_external_api; do
    g++ "${flags[@]}" -c "tests/$name.cpp" -o "$tmp/$name.o"
    g++ -Wl,--allow-multiple-definition "$tmp/$name.o" "$tmp/host.o" -o "$tmp/$name" -ldl -lpthread -lm
    mkdir "$tmp/$name-data"
    TMPDIR="$tmp" "$tmp/$name" "$tmp/$name-data"
done
g++ "${flags[@]}" tests/test_sequences.cpp -o "$tmp/test_sequences"
TMPDIR="$tmp" "$tmp/test_sequences"
