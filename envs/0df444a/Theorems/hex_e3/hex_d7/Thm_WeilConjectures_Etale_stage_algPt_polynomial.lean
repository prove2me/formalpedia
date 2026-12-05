-- Prove2me | Theorems.hex_e3.hex_d7.Thm_WeilConjectures_Etale_stage_algPt_polynomial
-- name    : WeilConjectures.Etale.stage_algPt_polynomial
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:08:34.38525+00:00
-- url     : https://prove2.me/theorems/e3d77ed4-d1cb-56bf-aae8-b62eb6159472
-- title:
--   The canonical geometric point of an affine scheme satisfies the algebraicity hypothesis
-- statement:
--   Let $A$ be a commutative ring and $\mathfrak p\in\operatorname{Spec}A$. Every element $z$ of an algebraic closure of $\kappa(\mathfrak p)$ is a root of the image of some polynomial $q\in A[X]$ whose image in $\kappa(\mathfrak p)[X]$ is nonzero.
-- source:
--   Auxiliary step, of this formalization, in the proof of “Surjectivity of the chart trace at a stage, on stalks over the closed point”, which follows E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

theorem WeilConjectures.Etale.stage_algPt_polynomial {A : Type} [CommRing A] (p : Spec (.of A)) :
    ∀ z : AlgebraicClosure ((Spec (.of A)).residueField p), ∃ q : Polynomial A,
      q.map (Spec.preimage (algPt (Spec (.of A)) p)).hom ≠ 0 ∧
      (q.map (Spec.preimage (algPt (Spec (.of A)) p)).hom).eval z = 0 := by sorry
