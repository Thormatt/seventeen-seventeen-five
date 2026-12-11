# Reproducing the (17,17,5) theorem

`SeventeenSeventeenFive.beal` states: if A, B, C are positive integers with A¹⁷ + B¹⁷ = C⁵, then
gcd(A, B, C) > 1. The stronger signed theorem
`SeventeenSeventeenFive.no_primitive_solution` rules out every nonzero primitive integer solution.

From a clean checkout, with [elan](https://github.com/leanprover/elan), git, python3 and about 15 GB free
(Mathlib about 7 GB):

```sh
repro/reproduce.sh            # logs go to repro-logs-<UTC time>/; exit status 0 means every step passed
```

The script fetches the prebuilt Mathlib for the pinned revision and builds the theorem. It scans the
140-module import closure for `sorry`, axioms and kernel bypasses, and re-checks every closure module
with `leanchecker`. Finally, it checks that `repro/StatementCheck.lean` proves the formal-conjectures
Beal statement at (17, 17, 5) using exactly `propext`, `Classical.choice` and `Quot.sound`. Mathlib
itself is taken from its cache and is not replayed.

Linux in Docker, testing exactly one commit:

```sh
C=$(git rev-parse HEAD); D=$(mktemp -d); git bundle create "$D/repo.bundle" HEAD
docker build -t seventeen-repro --build-arg COMMIT="$C" -f repro/Dockerfile "$D"
O="$PWD/repro-out-$(date -u +%Y%m%dT%H%M%SZ)"; mkdir "$O"   # a fresh, empty log folder per run
docker run --rm -v "$O:/home/lean/logs" seventeen-repro
```
