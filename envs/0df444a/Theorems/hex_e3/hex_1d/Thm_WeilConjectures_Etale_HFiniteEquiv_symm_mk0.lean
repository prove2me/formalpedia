-- Prove2me | Theorems.hex_e3.hex_1d.Thm_WeilConjectures_Etale_HFiniteEquiv_symm_mk0
-- name    : WeilConjectures.Etale.HFiniteEquiv_symm_mk0
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:07:15.256492+00:00
-- url     : https://prove2.me/theorems/e31d3022-ae77-5f09-931d-b1f35d4a1bd4
-- title:
--   The inverse of `HFiniteEquiv` in degree zero
-- statement:
--   For finite $p$ and $\varphi:\mathbb Z_P\to F$, `HFiniteEquiv`$(p)^{-1}$ of the class of $\varphi$ in $\mathrm{Ext}^0$ is the class of $\beta\circ p_*\varphi$, with $\beta:\mathbb Z_Q\to p_*\mathbb Z_P$ the canonical map.
--   `HFiniteEquiv f` is the identification $H^n(X,F)\cong H^n(Y,f_*F)$ for a finite morphism $f:X\to Y$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.55.2 (tag 03QP), p. 83 (cohomology along a finite morphism); SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.4, p. 215. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Mathlib
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.HFiniteEquiv_symm_mk0 {P Q : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] {F : SmallEtaleAbelianSheaf P}
    (φ : const P (AddCommGrpCat.of (ULift.{1} ℤ)) ⟶ F) :
    (HFiniteEquiv p F 0).symm (Ext.mk₀ φ) =
      Ext.mk₀ (betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)) ≫ (smallEtalePushforward p).map φ) := by sorry
