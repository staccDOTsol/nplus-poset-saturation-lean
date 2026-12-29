# Explicit Upper Bound `sat*(n, N+) <= 15.5 * sqrt(n - 3) + 10` in Lean 4

Standalone, zero-Mathlib, zero-`Std` Lean `4.37.1` formalization proving an explicit upper bound on the induced poset saturation number `sat*(n, N+)` for all `n >= 12`, improving the general-`n` constant in Theorem 3 of Maria-Romina Ivan and Sean Jaffe, *"The Bounded-Linear Dichotomy in Poset Saturation is False"* (`arXiv:2612.44961v1`, Dec 28, 2026) from `300` to `15.5` (a `19.35x` asymptotic tightening), and to `15` whenever `floor(sqrt(n - 3))` is odd, with a completely explicit, zero-greedy construction.

## Poset `N+` ("the camel")

`N+` is the 5-element poset with minimal elements `{a, b, c}`, maximal elements `{X, Y}`, and strict relations `a < X, b < X, c < X, c < Y` (all other pairs incomparable).

## Main Formalized Theorem

`NPlusSat.nplus_sat_upper` in [NPlusSat.lean](NPlusSat.lean):

```lean
theorem nplus_sat_upper (n : Nat) (hn : 12 ≤ n) :
    ∃ F : List (Fin n → Bool),
      isNPlusFree F ∧
      isNPlusSaturated F ∧
      2 * F.length ≤ 31 * Nat.sqrt (n - 3) + 20 ∧
      (Nat.sqrt (n - 3) % 2 = 1 → F.length ≤ 15 * Nat.sqrt (n - 3) + 10) ∧
      (n - 3 = Nat.sqrt (n - 3) * Nat.sqrt (n - 3) → F.length ≤ 6 * Nat.sqrt (n - 3) + 8) ∧
      (n - 3 = Nat.sqrt (n - 3) * (Nat.sqrt (n - 3) + 1) → F.length ≤ 8 * Nat.sqrt (n - 3) + 10)
```

Also included: `NPlusSat.isNPlus_gives_embedding`, proving that `isNPlus a b c X Y` yields an injective (`SetEq`-separating) order-reflecting and order-preserving embedding of the inductive 5-element poset `NPlusPt` with order `nplusLe`.

Because the number of distinct subsets represented by a list `F : List (Fin n -> Bool)` is at most `F.length` (and `isNPlusSaturated F` quantifies over all `Z : Fin n -> Bool` not `SetEq` to any element of `F`), this proves unconditionally for all `n >= 12` with `k = floor(sqrt(n - 3))`:

| Regime | Upper Bound on `sat*(n, N+)` | Prior Bound (`arXiv:2612.44961v1`) |
|---|---|---|
| All `n >= 12` | `15.5 * k + 10` (`2 * |F| <= 31 * k + 20`) | `300 * k + 8` (Thm 3, greedy closure) |
| Odd `k = floor(sqrt(n - 3))` | `15 * k + 10` | `300 * k + 8` (Thm 3, greedy closure) |
| `n = k * (k + 1) + 3` | `8 * k + 10` | `300 * k + 8` (Thm 3, greedy closure) |
| `n = k * k + 3` | `6 * k + 8` | `6 * k + 8` (Thm 2, recovered) |

## Construction Overview

Let `m = n - 3` and `k = floor(sqrt(m)) >= 3`. Reserve three marker elements `w_0, w_1, w_2` outside the ground set `G` of size `m`. For each partition `i in {0, 1, 2}` of `G` into parts `P_{i,c}`, include `emptyset`, `[n]`, `{w_i, w_{i+1}}`, `G union {w_i}`, and for each part `P_{i,c}`:

- a lower chain stripping elements of `lowEx(i, c)` from `P_{i,c} union {w_i}` in order, and
- an upper Boolean lattice adding subsets of `hiEx(i, c)` (`|hiEx| <= 2`) to `(G \ P_{i,c}) union {w_i, w_{i+1}}`.

All `n >= 12` split cleanly into two explicit grid regimes:

1. **Square regime (`sqPart`, `m = k^2 + r`, `0 <= r < k`):** `k x k` grid with columns, rows, and cyclic diagonals `(row + col) mod k`. Place `r` extras `e_t` (`0 <= t < r`) on the main diagonal `(t, t)` (`col = t, row = t, diag = 2t mod k`), with `lowEx = hiEx`. Every diagonal hits at most `2` extras (at most `1` when `k` is odd).
2. **Rectangular regime (`rectPart`, `m = k(k + 1) + s`, `0 <= s <= k`):** `k x (k + 1)` grid with `k + 1` columns (`C`), `k` rows (`R`), and `k` cyclic diagonals `(row + col) mod k` (`D`). Row `r` and diagonal `r` share two cells: `(r, 0)` and `(r, k)`. Put `(r, k)` in `hiEx(R_r)` and first in `lowEx(D_r)`. Place `s` extras `e_t` (`0 <= t < s`) at `(t, t)` (`col = t, row = t, diag = 2t mod k`) in both `lowEx` and `hiEx`. For even `k`, odd diagonals receive zero extras, bounding the family size by `8k + 10 + 7s + (k / 2 if k even else 0) <= 15.5k + 10` (and `<= 15k + 10` for odd `k`).

The family size formulas are exact for `rectPart` at `s = k` (`n = 18`: `55`, `n = 27`: `72`, `n = 38`: `85`, `n = 51`: `103`).

## Scope Note

This work improves the general-`n` upper bound constant in `arXiv:2612.44961v1` Theorem 3 (`\label{main}`, line 641; Theorem 1 is `sat*(n, N+) = Theta(sqrt(n))`, Theorem 2 is `6k + 8` for `n = k^2 + 3`) from `300` to `15.5` (and `15` for odd `k`), removes the greedy closure step, recovers `6k + 8` at `n = k^2 + 3`, and establishes `8k + 10` at `n = k(k + 1) + 3`. It also strictly supersedes the earlier `21 * sqrt(n - 3) + 8` upper bound in [`staccDOTsol/poset-sat-21sqrt`](https://github.com/staccDOTsol/poset-sat-21sqrt). It does not change the lower bound `sat*(n, N+) >= 2 * sqrt(n)` or determine the exact asymptotic constant of `sat*(n, N+) / sqrt(n)`.

## Verification

### Lean 4.37.1 (Zero Mathlib, Zero `Std`, Zero `sorry`, Zero `native_decide`)

```sh
nice -n 15 elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false NPlusSat.lean
```

Verified output:
- Exit code `0`, `0` errors, `0` warnings.
- `#print axioms NPlusSat.nplus_sat_upper`: `[propext, Classical.choice, Quot.sound]`.
- `#print axioms NPlusSat.isNPlus_gives_embedding`: no axioms.

### Independent C++17 Exhaustive Cross-Check

```sh
clang++ -O3 -std=c++17 verify_nplus_sat.cpp -o verify_nplus_sat && ./verify_nplus_sat
```

Checks `N+`-freeness and exact bound for all `n = 12..60`, and exhaustively checks every one of the `2^n` subsets for `n = 12..18` (`uncov = 0` for all `n = 12..18`).

Sample outputs:
- `n=12 k=3 sq |F|=26 free=1 uncov=0` (`6*3 + 8 = 26`)
- `n=15 k=3 rect |F|=34 free=1 uncov=0` (`8*3 + 10 = 34`)
- `n=18 k=3 rect |F|=55 free=1 uncov=0` (`15*3 + 10 = 55`)
- `n=19 k=4 sq |F|=32 free=1` (`6*4 + 8 = 32`)
- `n=23 k=4 rect |F|=42 free=1` (`8*4 + 10 = 42`)
- `n=27 k=4 rect |F|=72 free=1` (`15*4 + 2 + 10 = 72`)
- `n=38 k=5 rect |F|=85 free=1` (`15*5 + 10 = 85`)
- `n=51 k=6 rect |F|=103 free=1` (`15*6 + 3 + 10 = 103`)

## Attribution and License

Author: Jarett Dunn (`@staccoverflow`). Licensed under MIT (see [LICENSE](LICENSE)).

Prior work credited: Maria-Romina Ivan and Sean Jaffe, *"The Bounded-Linear Dichotomy in Poset Saturation is False"*, `arXiv:2612.44961v1` (December 28, 2026).
