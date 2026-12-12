-- Prove2me | Theorems.hex_fd.hex_4e.Thm_HypercubeBirkhoffGapV3_popcount_shift_top
-- name    : HypercubeBirkhoffGapV3.popcount_shift_top
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:27:36.919247+00:00
-- url     : https://prove2.me/theorems/fd4e0e09-4731-5397-aebd-42ac67ce0efa
-- title:
--   Popcount shift top: Theorem 4c (Exact Balanced Subset-Parity Count `2^(L-1)` for ALL `L >= 1` via Bijection `S ↦ S + 2^(L-1)`):
-- statement:
--   Theorem 4c (Exact Balanced Subset-Parity Count `2^(L-1)` for ALL `L >= 1` via Bijection `S ↦ S + 2^(L-1)`):
--       Splits `{0, ..., 2^L - 1}` into `{0..2^(L-1)-1}` and `{2^(L-1)..2^L-1}`: adding `2^(L-1)` flips bit `L-1`,
--       changing `popcount` by `+1` and hence flipping parity! Therefore exactly half (`2^(L-1)`) of all `2^L`
--       Walsh modes have even popcount and exactly half (`2^(L-1)`) have odd popcount!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeBirkhoffGapV3.popcount_shift_top` from `src/lean/HypercubeBirkhoffGapV3.lean` (`ARR-2026-1A608PTGTC9XX9JZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels", AIRR.SCIENCE record ARR-2026-1A608PTGTC9XX9JZ, https://airr.science/papers/ARR-2026-1A608PTGTC9XX9JZ/ (DOI: 10.5281/zenodo.24659600) — src/lean/HypercubeBirkhoffGapV3.lean#L1111-L1142

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem HypercubeBirkhoffGapV3.popcount_shift_top (S L : Nat) (hS : S < 2 ^ L) :
    popcount (S + 2 ^ L) (L + 1) = popcount S L + 1 ∧ popcount S (L + 1) = popcount S L := by sorry
