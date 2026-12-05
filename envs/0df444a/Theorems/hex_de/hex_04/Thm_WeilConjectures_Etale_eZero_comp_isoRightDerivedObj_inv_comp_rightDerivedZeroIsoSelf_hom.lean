-- Prove2me | Theorems.hex_de.hex_04.Thm_WeilConjectures_Etale_eZero_comp_isoRightDerivedObj_inv_comp_rightDerivedZeroIsoSelf_hom
-- name    : WeilConjectures.Etale.eZero_comp_isoRightDerivedObj_inv_comp_rightDerivedZeroIsoSelf_hom
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:38:47.394159+00:00
-- url     : https://prove2.me/theorems/de047849-255d-5cde-a0f5-432fd0543e39
-- title:
--   The degree-zero reading of a pushforward through an injective resolution is the identity
-- statement:
--   For $p:W\to Z$, a sheaf $F$ on $W$ with injective resolution $P$, the identification $p_*F\cong H^0(p_*P)$ (`eZero`), followed by $H^0(p_*P)\cong R^0p_*F$ and $R^0p_*F\cong p_*F$, is the identity.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.20.2 (tag 05TI), p. 71 (right derived functors computed on injective resolutions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (eZero)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

theorem WeilConjectures.Etale.eZero_comp_isoRightDerivedObj_inv_comp_rightDerivedZeroIsoSelf_hom {W Z : Scheme.{0}}
    (p : W ⟶ Z) {F : SmallEtaleAbelianSheaf W} (P : InjectiveResolution F) :
    eZero p P ≫ (P.isoRightDerivedObj (smallEtalePushforward p) 0).inv ≫
      (smallEtalePushforward p).rightDerivedZeroIsoSelf.hom.app F = 𝟙 _ := by sorry
