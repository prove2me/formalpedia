-- Prove2me | Theorems.hex_fc.hex_0c.Thm_IsingPottsLadderV4_mat2_trace_recurrence
-- name    : IsingPottsLadderV4.mat2_trace_recurrence
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:38:18.301318+00:00
-- url     : https://prove2.me/theorems/fc0c4565-90f4-5319-9cc5-e478af314335
-- title:
--   Mat2 trace recurrence: Theorem 1c (Exact Cayley-Hamilton Recurrence for Arbitrary `2×2` Matrix):
-- statement:
--   Theorem 1c (Exact Cayley-Hamilton Recurrence for Arbitrary `2×2` Matrix):
--       For EVERY `2×2` matrix `A` and EVERY `n : Nat`, `tr(A^(n+2)) = tr(A) * tr(A^(n+1)) - det(A) * tr(A^n)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IsingPottsLadderV4.mat2_trace_recurrence` from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L380-L386

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.mat2_trace_recurrence (A : Mat2) (n : Nat) :
    mat2Tr (mat2Pow A (n + 2)) =
    mat2Tr A * mat2Tr (mat2Pow A (n + 1)) - mat2Det A * mat2Tr (mat2Pow A n) := by sorry
