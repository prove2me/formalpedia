-- Prove2me | Theorems.hex_fc.hex_db.Thm_IDPDilation_theorem_21_integrality_gap
-- name    : IDPDilation.theorem_21_integrality_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:53:35.211256+00:00
-- url     : https://prove2.me/theorems/fcdbcd66-d3c3-5caa-8da2-dd7fd49f15fc
-- title:
--   With fractional $b^*$, the system $y+Y_Zx_Z=b^*$ has no integral solution although (25) is feasible (gap in the proof of Lig26 Theorem 21)
-- statement:
--   There are $Y_R\in\mathbb R^{1\times1}$, $Y_Z\in\mathbb Z^{1\times1}$, $b^*\in\mathbb R$ and $u_R\in\mathbb R$ such that:
--
--   1. the shared constraint of (25) is feasible: some $x_R$ with $0\le x_R\le u_R$ and some $x_Z\in\mathbb Z$ satisfy $Y_Rx_R+Y_Zx_Z=b^*$;
--   2. the system $y+Y_Zx_Z=b^*$ used in the proof (Lemma 18 with $C=I$ and right-hand side $b^*$) has no solution with $y\in\mathbb Z$ and $x_Z\in\mathbb Z$.
--
--   Concretely $Y_R=1$, $Y_Z=0$, $b^*=\tfrac12$, $u_R=1$, witnessed by $x_R=\tfrac12$, $x_Z=0$. In general $Y_Zx_Z\in\mathbb Z^k$, so $y=b^*-Y_Zx_Z$ is integral only if $b^*\in\mathbb Z^k$. Theorem 21 allows $b\in\mathbb R^m$, and Lemma 18 needs an integral right-hand side.
--
--   The gap is repaired by taking $y=Y_Zx_Z$ instead, as in `IDPDilation.theorem_21_shifted_reformulation`.
--
--   **Formalization Note** $Y_Zx_Z$ over $\mathbb R$ is written with the entrywise cast `YZ.map Int.cast`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix C, p. 38, proof of Theorem 21: b* ∈ R^k is allowed ('b_R ∈ R^{m_R}, b* ∈ R^k, and b_Z ∈ Z^{m_Z}'), but the proof creates 'k variables y ∈ Z^k that represent the contribution Y_R x_R' and applies 'Lemma 18 to the constraint matrices C = I, A = [Y_Z; X_Z] … right-hand side vector b = [b*; b_Z]', which requires y + Y_Z x_Z = b* with y integral.

import Mathlib

namespace IDPDilation

theorem theorem_21_integrality_gap :
    ∃ (YR : Matrix (Fin 1) (Fin 1) ℝ) (YZ : Matrix (Fin 1) (Fin 1) ℤ) (bstar : Fin 1 → ℝ)
      (uR : Fin 1 → ℝ),
      (∃ (xR : Fin 1 → ℝ) (xZ : Fin 1 → ℤ), 0 ≤ xR ∧ xR ≤ uR ∧
        YR.mulVec xR + (YZ.map (Int.cast : ℤ → ℝ)).mulVec (fun j => (xZ j : ℝ)) = bstar) ∧
      ¬ ∃ (y : Fin 1 → ℤ) (xZ : Fin 1 → ℤ),
        (fun i => (y i : ℝ)) + (YZ.map (Int.cast : ℤ → ℝ)).mulVec (fun j => (xZ j : ℝ)) = bstar := by
  sorry

end IDPDilation
