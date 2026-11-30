-- Prove2me | Theorems.hex_f9.hex_72.Thm_LateralTheory_KummerTheory_AW_sec_map_zsmul
-- name    : LateralTheory.KummerTheory.AW.sec_map_zsmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:15:45.394841+00:00
-- url     : https://prove2.me/theorems/f97252ee-6fef-5f7f-b0b0-45d941d9897b
-- title:
--   AW: sec map zsmul
-- statement:
--   The AW construction uses the sec map zsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CupAWCutEv.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CupAWCutEv.lean#L55-L57

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AW
variable {R : Type} [CommRing R]
variable {E : Spc} {I : Cx R} {n : ℤ}

theorem LateralTheory.KummerTheory.AW.sec_map_zsmul {F G : Shv R} (c : ℤ) (φ : F ⟶ G) {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (c • φ) x = c • Sec.map φ x := by sorry
