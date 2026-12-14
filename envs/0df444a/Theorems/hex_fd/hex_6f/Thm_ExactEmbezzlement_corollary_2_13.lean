-- Prove2me | Theorems.hex_fd.hex_6f.Thm_ExactEmbezzlement_corollary_2_13
-- name    : ExactEmbezzlement.corollary_2_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:35.076866+00:00
-- url     : https://prove2.me/theorems/fd6fef59-39e6-50ec-8b9c-6388dce1927f
-- title:
--   Corollary 2.13 — neither $M$ nor $M^\prime$ is finite
-- statement:
--   If $(R,T,\psi)$ exactly embezzles $\varphi$ in $(M,M',H)$, then neither $M$ nor $M'$ is finite: each contains an isometry that is not unitary.
--
--   Differences from the source: none.
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Corollary 2.13, p. 14 (PDF page 14)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_db.hex_34.Def_ExactEmbezzlement_Types

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- Corollary 2.13 (arXiv:2605.22713v2, p. 14): if `(R, T, ψ)` exactly embezzles `φ` in
`(M, M', H)`, neither `M` nor `M'` is finite. -/
theorem corollary_2_13 {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R T : BlockMat d H) (ψ : H) (h : IsBipartite M φ R T ψ) :
    ¬ IsFiniteAlg (M : Set (H →L[ℂ] H)) ∧ ¬ IsFiniteAlg (M.commutant : Set (H →L[ℂ] H)) := by sorry

end ExactEmbezzlement
