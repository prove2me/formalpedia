-- Prove2me | Theorems.hex_f9.hex_15.Thm_GlobalTheory_AbLaw_ExtProd_isAffineOpen_inf
-- name    : GlobalTheory.AbLaw.ExtProd.isAffineOpen_inf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T07:55:47.182487+00:00
-- url     : https://prove2.me/theorems/f915e0c0-bfda-5a41-b782-103224527e44
-- title:
--   Ext Prod: is Affine Open inf
-- statement:
--   The Ext Prod construction uses the is Affine Open inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsSecOnRTensorEquiv.lean#L139-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsSecOnRTensorEquiv.lean#L139-L145

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_01.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSecOnRTensorEquiv
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.ExtProd
variable {R : Type} [CommRing R] {Y Y' Z : Scheme.{0}} {f : Y ⟶ Spec (CommRingCat.of R)}
  {f' : Y' ⟶ Spec (CommRingCat.of R)} {p₁ : Z ⟶ Y} {p₂ : Z ⟶ Y'}

theorem GlobalTheory.AbLaw.ExtProd.isAffineOpen_inf (H : IsPullback p₁ p₂ f f') {U : Y.Opens} {W : Y'.Opens}
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) : IsAffineOpen (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ W) := by sorry
