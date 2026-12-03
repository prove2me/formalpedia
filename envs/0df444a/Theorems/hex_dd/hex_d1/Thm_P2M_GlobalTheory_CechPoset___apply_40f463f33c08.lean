-- Prove2me | Theorems.hex_dd.hex_d1.Thm_P2M_GlobalTheory_CechPoset___apply_40f463f33c08
-- name    : P2M_GlobalTheory_CechPoset___apply_40f463f33c08
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:03:07.286503+00:00
-- url     : https://prove2.me/theorems/ddd16414-3930-5d7c-8c74-5f22c7030a13
-- title:
--   P2 M Global Theory Cech Poset   apply 40f463f33c08: P2 M Global Theory Cech Poset   apply 40f463f33c08
-- statement:
--   The P2 M Global Theory Cech Poset   apply 40f463f33c08 construction uses the P2 M Global Theory Cech Poset   apply 40f463f33c08 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardNonempty.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardNonempty.lean#L56-L60

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_a6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardNonempty
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.CechDR
open GlobalTheory GlobalTheory.CechPoset
variable {κ : Type} [LinearOrder κ]
variable {R : Type} [CommRing R] (F : (NE κ)ᵒᵖ ⥤ CommAlgCat.{0} R)

theorem P2M_GlobalTheory_CechPoset___apply_40f463f33c08 (p : ℕ) (x : CC F p) (t : {s : Finset κ // s.card = p + 1 + 1}) :
    δ F p x t = ∑ i : t.1, GlobalTheory.cubeSign t.1 i.1 •
      mp F (homOf (a := ne _ (card_nonempty (GlobalTheory.Cube.eraseIdx t i))) (b := ne _ (card_nonempty t))
        (Finset.erase_subset i.1 t.1)) (x (GlobalTheory.Cube.eraseIdx t i)) := by sorry

alias «GlobalTheory».«CechPoset».«δ_apply» := P2M_GlobalTheory_CechPoset___apply_40f463f33c08
