#!/bin/sh
# Build the pinned d4 counter into a new directory on Linux x86_64.
set -eu
script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
if [ "$#" -ne 1 ] || [ -e "$1" ]; then
    printf 'Usage: %s NEW_DIRECTORY\n' "$0" >&2
    exit 2
fi
if [ "$(uname -s)" != Linux ] || [ "$(uname -m)" != x86_64 ]; then
    printf 'This build uses the Linux x86_64 PaToH distribution\n' >&2
    exit 2
fi
for command in curl tar sha256sum g++ cmake make ninja git ar patch; do
    command -v "$command" >/dev/null
done
mkdir -p "$1"
cd "$1"
root=$(pwd)
mkdir sources bin
curl -fL https://api.github.com/repos/crillab/d4v2/tarball/15eff31962466804a48374826b9e5a746fc2766e -o d4.tar.gz
curl -fL https://faculty.cc.gatech.edu/~umit/PaToH/patoh-Linux-x86_64.tar.gz -o patoh.tar.gz
cat > archives.sha256 <<'HASHES'
a3b49a1c786166c891b3de8ed5a5d5522d6215a0bbc49a1c16f883cf2d4b1490  d4.tar.gz
2000c4c6bef99fa07248554ee0c4c82a99dc0c1ee5cb6e4151158536816dc4fd  patoh.tar.gz
HASHES
sha256sum -c archives.sha256
mkdir sources/d4 sources/patoh
tar --no-same-owner -xzf d4.tar.gz -C sources/d4 --strip-components=1
tar --no-same-owner -xzf patoh.tar.gz -C sources/patoh --strip-components=2
cp sources/patoh/libpatoh.a sources/patoh/patoh.h sources/d4/3rdParty/patoh/
cp "$script_dir/d4-weight-detection.patch" .
(cd sources/d4 && patch -p1 < "$root/d4-weight-detection.patch")
sha256sum d4-weight-detection.patch > patches.sha256
{
    uname -srm
    g++ --version
    cmake --version
    printf 'd4v2 15eff31962466804a48374826b9e5a746fc2766e\n'
    printf 'PaToH 3.3 Linux x86_64; see archives.sha256\n'
} > build-info.txt
cd sources/d4
make -C 3rdParty/flowCutter -j2 DEBUG=2
(cd 3rdParty/glucose-3.0/core && make libst -j2)
cp 3rdParty/glucose-3.0/core/lib_static.a 3rdParty/glucose-3.0/core/lib_glucose.a
(cd 3rdParty/bipe/3rdParty/glucose-3.0/core && make libst -j2)
cmake -S 3rdParty/bipe -B 3rdParty/bipe/build -GNinja -DBUILD_MODE=2
cmake --build 3rdParty/bipe/build -j2
cd 3rdParty/bipe/build
cp libbipe.a libbipetmp.a
printf 'create libbipe.a\naddlib libbipetmp.a\naddlib ../3rdParty/glucose-3.0/core/libglucose.a\nsave\nend\n' | ar -M
cd "$root/sources/d4"
cmake -S . -B build -GNinja -DBUILD_MODE=2
cmake --build build -j2
cd build
cp libd4.a libd4tmp.a
printf 'create libd4.a\naddlib libd4tmp.a\naddlib ../3rdParty/flowCutter/libflowCutter.a\naddlib ../3rdParty/patoh/libpatoh.a\naddlib ../3rdParty/glucose-3.0/core/lib_glucose.a\naddlib ../3rdParty/bipe/build/libbipe.a\nsave\nend\n' | ar -M
cd ../demo/counter
make s -j2
cp build/counter_static "$root/bin/d4"
cd "$root"
sha256sum bin/d4 > binaries.sha256
