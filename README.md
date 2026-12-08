# Singular Series Core — Lean 4 Formalization

A self-contained Lean 4 + Mathlib formalization of the **elementary algebraic core** of a
Goldbach-type four-correlation singular-series bound. The file compiles clean with
zero `sorry` (verified with Lean 4.36.0 + Mathlib).

## What is formalized

Setup: an even integer `N`, a shift `k` with `30 ∣ k`, and primes `p`. Define the
residue counts (cardinalities of distinct residue classes)

- `s2 = |{xs, ys}|`, `s3 = |{xs, ys, 0}|`, `s3' = |{xs, ys, N % p}|`,
  `s4 = |{xs, ys, 0, N % p}|`

where `xs = (32k²) % p` and `ys = (N % p + p − (18k²) % p) % p` — the 3-4-5
Pythagorean-shift structure. Local factor `c p = 2/(p−2)²` for `p > 5`, `0` otherwise.

The formalized chain (all in `SingularSeriesCore2.lean`):

| Lemma | Statement |
|---|---|
| `perPrime_le` | `(p−s3)(p−s3') ≤ (1 + c p)·(p−s2)(p−s4)` for prime `p`, `30 ∣ k` |
| `two_div` | `2/(m(m−1)) = 2/(m−1) − 2/m` |
| `telescoping` | `∑_{m ∈ [5,M]} 2/(m(m−1)) = 1/2 − 2/M` |
| `sum_c_le_half` | `∑_{p ≤ z prime} c p ≤ 1/2` |
| `core_product_le_four` | `∏_{p ≤ z} (p−s3)(p−s3') ≤ 4 · ∏_{p ≤ z} (p−s2)(p−s4)` |

plus helper arithmetic (`arithPerPrime`, `card_constraints`,
`prod_one_add_le_inv_one_sub`, `reindex_sum`).

The heart is `core_product_le_four`: the local-ratio product over primes is bounded
by 4 — a template for "local factor product ≤ constant" arguments in sieve-theoretic
singular series estimates.

## Build

```bash
lake init <name> --lean="leanprover/lean4:v4.36.0"   # or use an existing Mathlib checkout
lake exe cache get
lake env lean SingularSeriesCore2.lean               # expect: no output, exit 0
```

## Scope and honest limits

- **This file does not prove the main theorem.** The full inequality
  `∑_{k ∈ shifts(N)} |left|·|right| ≤ 4 ∑ |mid|·|inter|` requires an analytic bridge
  (Selberg upper bounds for `|left|`, `|right|` and a lower bound for `|inter|`).
  The latter is a shifted-prime-pair lower bound — parity-barrier territory
  (twin-prime-hard). It is **not** formalized here and may not be reachable with
  current methods.
- Numerical verification (independent of this file) checked the main inequality on
  `[46954, 2·10⁶)` with zero violations, which motivates the bound constant 4 and the
  threshold `N₀ = 46954`.
- The companion main file (`PythagoreanShiftMidEdgeOverlap.lean`) reduces the full
  statement to a single open hypothesis `hC'` (the bridge above) and is **not**
  sorry-free.
