-- Prove2me | Theorems.hex_e9.hex_ef.Thm_QCTradeoff_theorem_9_1
-- name    : QCTradeoff.theorem_9_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:27:58.350682+00:00
-- url     : https://prove2.me/theorems/e9ef48dc-7840-5686-b918-b311446e54b2
-- title:
--   Theorem 9.1 — symmetry: $M(E,\mathcal P,R)=M(E,\mathcal P_G,R)$
-- statement:
--   Let a finite group $G$ act on the labels of a $G$-invariant set of pure states (Eq. (120)), and let the AVS $\mathcal P$ be a convex set of distributions on the labels that is stable under $p\mapsto p^g$ (Eq. (121)). Then
--   $$M(E,\mathcal P,R)=M(E,\mathcal P_G,R)\quad(\text{Eq. }(123)),$$
--   with $\mathcal P_G$ the $G$-invariant members of $\mathcal P$.
--
--   Differences from the source:
--   - generalization: "a projective unitary representation U_g" with (120) → unitaries U_g satisfying (120), no representation property; reason: only (120) is used (Proposition 5.2 for the rotations U_g in Eq. (124)); a projective representation satisfying (120) is an instance
--   - encoding: "we may assume that P is convex" (p. 35) → hypothesis Convex ℝ P; reason: the text makes this standing assumption before defining P_G; without it P = {p, p^g} has P_G = ∅ while conv(P) has invariant members
--   - encoding: finite group G ("the same applies for compact groups") → [Fintype G]; reason: the section presents the finite case; with finitely many labels the action factors through a finite permutation group
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Theorem 9.1, p. 35

import Mathlib
import Definitions.hex_63.hex_c1.Def_QCTradeoff_AVS
import Definitions.hex_52.hex_35.Def_QCTradeoff_Symmetry

set_option autoImplicit false

open Matrix

namespace QCTradeoff

/-- **Theorem 9.1** (arXiv:quant-ph/0204038v1, p. 35, Eq. (123)). Let a finite group `G` act on the labels
of a `G`-invariant set of pure states (Eq. (120)) and let the AVS `P` be a convex set of
distributions, stable under `p ↦ p^g` (Eq. (121); "we may assume that `P` is convex", p. 35). Then
`M(E, P, R) = M(E, P_G, R)` with `P_G` the `G`-invariant members of `P` (Eq. (122)). -/
theorem theorem_9_1 {ι H : Type} [Fintype ι] [Fintype H] [DecidableEq H] (G : Type) [Group G]
    [Fintype G] [MulAction G ι] (ψ : ι → H → ℂ) (hψ : ∀ i, IsUnitVec (ψ i))
    (hG : IsGInvariantStates G ψ) (P : Set (ι → ℝ)) (hP : P ⊆ stdSimplex ℝ ι)
    (hconv : Convex ℝ P) (hstab : ∀ p ∈ P, ∀ g : G, translate p g ∈ P) (R : ℝ) :
    MAVS ψ P R = MAVS ψ (invariantPart G P) R := by sorry

end QCTradeoff
