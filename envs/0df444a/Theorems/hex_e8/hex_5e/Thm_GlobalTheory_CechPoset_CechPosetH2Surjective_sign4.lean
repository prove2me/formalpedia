-- Prove2me | Theorems.hex_e8.hex_5e.Thm_GlobalTheory_CechPoset_CechPosetH2Surjective_sign4
-- name    : GlobalTheory.CechPoset.CechPosetH2Surjective.sign4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:44:25.562206+00:00
-- url     : https://prove2.me/theorems/e85e9c2a-0f26-5ee8-8522-038b31567cc5
-- title:
--   Cech Poset H2 Surjective: sign4
-- statement:
--   The Cech Poset H2 Surjective construction uses the sign4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PosetTwoCocycleEqCechImageAddCoboundary.lean#L173-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PosetTwoCocycleEqCechImageAddCoboundary.lean#L173-L179

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_a6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardNonempty
import Definitions.hex_92.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosetTwoCocycleEqCechImageAddCoboundary
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CechPoset
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CechPoset
open GlobalTheory.CechPoset.CechPosetH2Surjective
variable {κ : Type} [LinearOrder κ] {R : Type} [CommRing R] {F : (NE κ)ᵒᵖ ⥤ CommAlgCat.{0} R}

theorem GlobalTheory.CechPoset.CechPosetH2Surjective.sign4 {i0 i1 i2 i3 : κ} (h01 : i0 < i1) (h12 : i1 < i2) (h23 : i2 < i3) :
    GlobalTheory.cubeSign ({i0, i1, i2, i3} : Finset κ) i0 = 1 ∧ GlobalTheory.cubeSign ({i0, i1, i2, i3} : Finset κ) i1 = -1 ∧
    GlobalTheory.cubeSign ({i0, i1, i2, i3} : Finset κ) i2 = 1 ∧ GlobalTheory.cubeSign ({i0, i1, i2, i3} : Finset κ) i3 = -1 := by sorry
