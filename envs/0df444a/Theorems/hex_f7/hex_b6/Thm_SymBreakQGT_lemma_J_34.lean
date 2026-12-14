-- Prove2me | Theorems.hex_f7.hex_b6.Thm_SymBreakQGT_lemma_J_34
-- name    : SymBreakQGT.lemma_J_34
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:48.012646+00:00
-- url     : https://prove2.me/theorems/f7b62da8-d480-5f90-9453-9cb02fb38197
-- title:
--   Lemma J.34 — Schur test for block operators: row and column sums of block norms ≤ M imply ‖A‖ ≤ M
-- statement:
--   **Lemma J.34** (Schur test for block operators; arXiv:2609.11926v3, SM p. 80). Let
--   `A = (A_{r,s})_{r,s=0}^N` be an operator on `⊕_{r=0}^N H_r` (Hilbert spaces), `A_{r,s} : H_s → H_r`.
--   If `sup_r Σ_s ‖A_{r,s}‖ ≤ M` and `sup_s Σ_r ‖A_{r,s}‖ ≤ M` (J.247), then `‖A‖ ≤ M`.
--
--   Differences from the source:
--   - encoding: ⊕_{r=0}^N H_r with Hilbert spaces H_r → PiLp 2 over Fin (N+1); reason: literal
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Lemma J.34, SM p. 80 (PDF 90)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma J.34** (Schur test for block operators; arXiv:2609.11926v3, SM p. 80). Let
`A = (A_{r,s})_{r,s=0}^N` be an operator on `⊕_{r=0}^N H_r` (Hilbert spaces), `A_{r,s} : H_s → H_r`.
If `sup_r Σ_s ‖A_{r,s}‖ ≤ M` and `sup_s Σ_r ‖A_{r,s}‖ ≤ M` (J.247), then `‖A‖ ≤ M`. -/
theorem lemma_J_34 (N : ℕ) (H : Fin (N + 1) → Type*) [∀ r, NormedAddCommGroup (H r)]
    [∀ r, InnerProductSpace ℂ (H r)] [∀ r, CompleteSpace (H r)]
    (A : ∀ r s, H s →L[ℂ] H r) (M : ℝ)
    (hrow : ∀ r, ∑ s, ‖A r s‖ ≤ M) (hcol : ∀ s, ∑ r, ‖A r s‖ ≤ M) :
    ∀ x : PiLp 2 H, ‖(WithLp.toLp 2 (fun r => ∑ s, A r s (x s)) : PiLp 2 H)‖ ≤ M * ‖x‖ := by sorry

end SymBreakQGT
