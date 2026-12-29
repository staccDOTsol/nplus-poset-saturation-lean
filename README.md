> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# Upper Bounds `sat*(n, N+) <= 11 * sqrt(n - 3) + 200 * (n - 3)^(1/4) + 10` (`limsup <= 11`) and `15.5 * sqrt(n - 3) + 10` in Lean 4

Standalone, zero-Mathlib, zero-`Std` Lean `4.37.1` formalizations tightening the induced poset saturation number `sat*(n, N+)` for all `n >= 12`, improving the general-`n` constant in Theorem 3 of Maria-Romina Ivan and Sean Jaffe, *"The Bounded-Linear Dichotomy in Poset Saturation is False"* (`arXiv:2612.44961v1`, Dec 28, 2026) from `300` down to:

1. **`limsup sat*(n, N+) / sqrt(n) <= 11`** (a **`27.27x`** asymptotic reduction) in [NPlusSat11.lean](NPlusSat11.lean) via recursive marker-extension (`sat*(n, N+) <= 11 * floor(sqrt(n - 3)) + 200 * floor(sqrt(floor(sqrt(n - 3)))) + 10` for all `n >= 12`), and
2. **`15.5 * sqrt(n - 3) + 10`** (a `19.35x` asymptotic reduction, `15 * sqrt(n - 3) + 10` for odd `floor(sqrt(n - 3))`) in [NPlusSat.lean](NPlusSat.lean) with a completely explicit, zero-greedy construction.

## Poset `N+` ("the camel")

`N+` is the 5-element poset with minimal elements `{a, b, c}`, maximal elements `{X, Y}`, and strict relations `a < X, b < X, c < X, c < Y` (all other pairs incomparable).

## Main Formalized Theorems

### 1. Recursive Marker-Extension Bound: `limsup <= 11` ([NPlusSat11.lean](NPlusSat11.lean))

```lean
theorem nplus_sat_11sqrt (n : Nat) (hn : 12 ≤ n) :
    ∃ F : List (Fin n → Bool),
      isNPlusFree F ∧
      isNPlusSaturated F ∧
      F.length ≤ 11 * Nat.sqrt (n - 3) + 200 * Nat.sqrt (Nat.sqrt (n - 3)) + 10

theorem nplus_sat_limsup_11 (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    ∃ N : Nat, ∀ n ≥ N, ∃ F : List (Fin n → Bool),
      isNPlusFree F ∧
      isNPlusSaturated F ∧
      q * F.length ≤ (11 * q + p) * Nat.sqrt (n - 3)
```

`NPlusSat11.lean` also preserves `NPlusSat.nplus_sat_upper` and `NPlusSat.isNPlus_gives_embedding`.

### 2. Explicit Zero-Greedy Bound: `<= 15.5 * sqrt(n - 3) + 10` ([NPlusSat.lean](NPlusSat.lean))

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

Also included in both files: `NPlusSat.isNPlus_gives_embedding`, proving that `isNPlus a b c X Y` yields an injective (`SetEq`-separating) order-reflecting and order-preserving embedding of the inductive 5-element poset `NPlusPt` with order `nplusLe`.

Because the number of distinct subsets represented by a list `F : List (Fin n -> Bool)` is at most `F.length` (and `isNPlusSaturated F` quantifies over all `Z : Fin n -> Bool` not `SetEq` to any element of `F`), these theorems give unconditional upper bounds on `sat*(n, N+)` for all `n >= 12` with `k = floor(sqrt(n - 3))` and `sk = floor(sqrt(k))`:

| Regime | Upper Bound on `sat*(n, N+)` | Prior Bound (`arXiv:2612.44961v1`) |
|---|---|---|
| Asymptotic (`limsup`) | `limsup sat*(n, N+) / sqrt(n) <= 11` | `300` (Thm 3) |
| All `n >= 12` (`NPlusSat11.lean`) | `11 * k + 200 * sk + 10` | `300 * k + 8` (Thm 3) |
| All `n >= 12`, zero-greedy (`NPlusSat.lean`) | `15.5 * k + 10` (`2 * |F| <= 31 * k + 20`) | `300 * k + 8` (Thm 3) |
| Odd `k`, zero-greedy (`NPlusSat.lean`) | `15 * k + 10` | `300 * k + 8` (Thm 3) |
| `n = k * (k + 1) + 3` | `8 * k + 10` | `300 * k + 8` (Thm 3) |
| `n = k * k + 3` | `6 * k + 8` | `6 * k + 8` (Thm 2, recovered) |

## Construction Overview

### Explicit Base Three-Partition (`NPlusSat.lean`)

Let `m = n - 3` and `k = floor(sqrt(m)) >= 3`. Reserve three marker elements `w_0, w_1, w_2` outside the ground set `G` of size `m`. For each partition `i in {0, 1, 2}` of `G` into parts `P_{i,c}`, include `emptyset`, `[n]`, `{w_i, w_{i+1}}`, `G union {w_i}`, and for each part `P_{i,c}`:

- a lower chain stripping elements of `lowEx(i, c)` from `P_{i,c} union {w_i}` in order, and
- an upper Boolean lattice adding subsets of `hiEx(i, c)` (`|hiEx| <= 2`) to `(G \ P_{i,c}) union {w_i, w_{i+1}}`.

All `n >= 12` split into two explicit grid regimes:

1. **Square regime (`sqPart`, `m = k^2 + r`, `0 <= r < k`):** `k x k` grid with columns, rows, and cyclic diagonals `(row + col) mod k`. Place `r` extras `e_t` (`0 <= t < r`) on `(t, t)` (`col = t, row = t, diag = 2t mod k`), with `lowEx = hiEx`.
2. **Rectangular regime (`rectPart`, `m = k(k + 1) + s`, `0 <= s <= k`):** `k x (k + 1)` grid with `k + 1` columns (`C`), `k` rows (`R`), and `k` cyclic diagonals `(row + col) mod k` (`D`). Put `(r, k)` in `hiEx(R_r)` and first in `lowEx(D_r)`. Place `s` extras `e_t` (`0 <= t < s`) at `(t, t)` in both `lowEx` and `hiEx`.

### Recursive Marker-Extension (`NPlusSat11.lean`)

Given any base 3-partition construction `T` on `n_0 = m_0 + 3` elements (with `T = sqPart k 0`, `|T| = 6k + 8`, or `T = rectPart k 0`, `|T| = 8k + 10`), any tail size `r >= 1` (`E` of size `r` disjoint from `[n_0]`), and any `N+`-free `N+`-saturated family `H` on `Fin r` containing `emptyset` and `[r]` (up to `SetEq`), `extFamily T r H` on `Fin (n_0 + r)` keeps:

- `emptyset` and `[n_0 + r]`,
- for each `i in {0, 1, 2}`:
  - every `lowSet` disjoint from `E`,
  - every `hiSet` unioned with all of `E`,
  - `{w_i, w_{i+1}} union prefE(t)` for `0 <= t <= r` (a maximal chain of size `r + 1`),
  - `(G_0 union {w_i}) union S` for `S in H` (`|H|` sets).

Every witness in the base saturation proof (`PolarSat`) puts `{a, b, c}` among `{Z, lowSet, pairSet}` (`E = emptyset`) and `{X, Y}` among `{Z, hiSet, topGSet}` (`E = [r]`), lifting directly to `n_0 + r`. The exact size is:

```text
|extFamily T r H| = |T| - 6 + 3 * (r + 1) + 3 * |H|
```

which yields `6k + 3r + 5 + 3*|H| <= 9k + 2 + 3*sat*(k, N+)` for `m = k^2 + r` (`0 < r < k`) and `8k + 3s + 7 + 3*|H| <= 11k + 7 + 3*sat*(k, N+)` for `m = k(k+1) + s` (`0 < s <= k`).

Base case `r <= 11` uses constructive greedy saturation `greedySatAux [] (allVecs r)` in pure Lean (`|H| <= 2^r`, zero `decide`). For `k <= 1911`, `nplus_sat_upper` already satisfies `F.length <= 11k + 200*sk + 10`; for `k >= 1912` (`sk >= 43`), `d <= 11` gives `7 + 3 * 2048 <= 200 * 43 + 10` and `12 <= d <= k` closes by strong induction (`600 * ssk + 27 <= 167 * sk`). The `+200 * (n - 3)^(1/4) + 10` lower-order term is deliberately loose for proof simplicity; `nplus_sat_limsup_11` yields the exact unconditional `limsup <= 11`.

## Scope Note

This work improves the general-`n` upper bound constant in `arXiv:2612.44961v1` Theorem 3 (`\label{main}`, line 641; Theorem 1 is `sat*(n, N+) = Theta(sqrt(n))`, Theorem 2 is `6k + 8` for `n = k^2 + 3`) from `300` to `15.5` (zero-greedy, `NPlusSat.lean`) and to `11 + o(1)` / `limsup <= 11` (`NPlusSat11.lean`). It also strictly supersedes the earlier `21 * sqrt(n - 3) + 8` upper bound in [`staccDOTsol/poset-sat-21sqrt`](https://github.com/staccDOTsol/poset-sat-21sqrt). It does not change the lower bound `sat*(n, N+) >= 2 * sqrt(n)` or determine the exact asymptotic constant of `sat*(n, N+) / sqrt(n)`.

## Verification

### Lean 4.37.1 (Zero Mathlib, Zero `Std`, Zero `sorry`, Zero `native_decide`)

```sh
nice -n 15 elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false NPlusSat11.lean
nice -n 15 elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false NPlusSat.lean
```

Verified outputs:
- `NPlusSat11.lean`: exit code `0`, `0` errors, `0` warnings.
  - `#print axioms NPlusSat.nplus_sat_11sqrt`: `[propext, Classical.choice, Quot.sound]`.
  - `#print axioms NPlusSat.nplus_sat_limsup_11`: `[propext, Classical.choice, Quot.sound]`.
  - `#print axioms NPlusSat.nplus_sat_upper`: `[propext, Classical.choice, Quot.sound]`.
  - `#print axioms NPlusSat.isNPlus_gives_embedding`: no axioms.
- `NPlusSat.lean` (unchanged from `5305eb6`): exit code `0`, `0` errors, `0` warnings.
  - `#print axioms NPlusSat.nplus_sat_upper`: `[propext, Classical.choice, Quot.sound]`.
  - `#print axioms NPlusSat.isNPlus_gives_embedding`: no axioms.

### Independent C++17 Cross-Checks

```sh
clang++ -O3 -std=c++17 verify_nplus_11sqrt.cpp -o verify_nplus_11sqrt && ./verify_nplus_11sqrt
clang++ -O3 -std=c++17 verify_nplus_sat.cpp -o verify_nplus_sat && ./verify_nplus_sat
```

`verify_nplus_11sqrt.cpp` checks `extFamily T r H` with greedy `H` (`{}`, `[r] in H`):
- Exhaustive `2^n` `uncov = 0` and `free = 1` for `REC_SQ k=3 r=1..5` (`n=13..17`: `32, 41, 56, 65, 77`) and `REC_RECT k=3 r=1..3` (`n=16..18`: `40, 49, 64`).
- `free = 1` and exact size formula for `REC_SQ k=4 r=1..7` (`38..104`) and `REC_RECT k=4 r=1..4` (`48..81`; `uncov` is not exhaustively checked for `n >= 20`).

`verify_nplus_sat.cpp` checks `N+`-freeness and exact bound for all `n = 12..60`, and exhaustively checks every one of the `2^n` subsets for `n = 12..18` (`uncov = 0`).

## Attribution and License

Author: Jarett Dunn (`@staccoverflow`). Licensed under MIT (see [LICENSE](LICENSE)).

Prior work credited: Maria-Romina Ivan and Sean Jaffe, *"The Bounded-Linear Dichotomy in Poset Saturation is False"*, `arXiv:2612.44961v1` (December 28, 2026).
