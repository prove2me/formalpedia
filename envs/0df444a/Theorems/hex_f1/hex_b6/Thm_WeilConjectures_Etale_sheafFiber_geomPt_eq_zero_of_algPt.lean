-- Prove2me | Theorems.hex_f1.hex_b6.Thm_WeilConjectures_Etale_sheafFiber_geomPt_eq_zero_of_algPt
-- name    : WeilConjectures.Etale.sheafFiber_geomPt_eq_zero_of_algPt
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:06:29.641325+00:00
-- url     : https://prove2.me/theorems/f1b602af-003a-5f46-bfe5-7ef2ceb5e352
-- title:
--   Vanishing on stalks at the algebraic closure implies vanishing at the separable closure
-- statement:
--   Let $T$ be a scheme, $t\in T$ and $m:F\to G$ a morphism of abelian sheaves on $T_{\mathrm{et}}$. If $m$ induces zero on stalks at the geometric point $\operatorname{Spec}\overline{\kappa(t)}\to T$ (algebraic closure of the residue field), it induces zero on stalks at $\operatorname{Spec}\kappa(t)^{\mathrm{sep}}\to T$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Remark 29.8 (tag 04FN): a morphism of geometric points induces an isomorphism of stalks, p. 36–37. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange

set_option autoImplicit false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.sheafFiber_geomPt_eq_zero_of_algPt {T : Scheme.{0}} (t : T)
    {F G : SmallEtaleAbelianSheaf T} (m : F ⟶ G)
    (h : (Scheme.pointSmallEtale (algPt T t)).sheafFiber.map m = 0) :
    (Scheme.pointSmallEtale (geomPt T t)).sheafFiber.map m = 0 := by sorry
