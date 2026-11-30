-- Prove2me | Theorems.hex_eb.hex_43.Thm_GlobalTheory_EtC_KummerSplit_smap_zero
-- name    : GlobalTheory.EtC.KummerSplit.smap_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:17:30.377408+00:00
-- url     : https://prove2.me/theorems/eb43c706-ff74-5819-9da5-3ebd7a69b7b7
-- title:
--   Kummer Split: smap zero
-- statement:
--   The Kummer Split construction uses the smap zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecEqZeroOfLoc.lean#L72-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecEqZeroOfLoc.lean#L72-L73

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecEqZeroOfLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KummerSplit

theorem GlobalTheory.EtC.KummerSplit.smap_zero {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} :
    Sec.map φ (0 : Sec F U) = 0 := by sorry
