-- Prove2me | Theorems.hex_e3.hex_5c.Thm_GlobalTheory_EtC_coindAug_f_zero
-- name    : GlobalTheory.EtC.coindAug_f_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:54:05.241011+00:00
-- url     : https://prove2.me/theorems/e35c59ee-91e1-5738-a9eb-13d939b79642
-- title:
--   Et C: coind Aug f zero
-- statement:
--   The Et C construction uses the coind Aug f zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCoinductionAugmentationCompDEqZero.lean#L74-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCoinductionAugmentationCompDEqZero.lean#L74-L78

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ca.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftHom
import Definitions.hex_d8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoinductionAugmentationCompDEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.EtC
variable {R : Type} [CommRing R]
variable {S : Type} [CommRing S]

theorem GlobalTheory.EtC.coindAug_f_zero (φ : R →+* S) (J : Shv R) :
    (coindAug φ J).f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 _).hom ≫ coindToHom φ J ≫
      (homSh J).map ((scalarsRes φ).π.f 0 ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (scalarsMod φ)).hom).op := by sorry
