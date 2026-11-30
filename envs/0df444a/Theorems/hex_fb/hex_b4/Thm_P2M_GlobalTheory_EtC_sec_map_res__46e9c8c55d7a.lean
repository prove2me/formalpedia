-- Prove2me | Theorems.hex_fb.hex_b4.Thm_P2M_GlobalTheory_EtC_sec_map_res__46e9c8c55d7a
-- name    : P2M_GlobalTheory_EtC_sec_map_res__46e9c8c55d7a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T23:05:58.093287+00:00
-- url     : https://prove2.me/theorems/fbb4d25f-6874-5b81-9655-0996f47b1b9e
-- title:
--   P2 M Global Theory Et C sec map res  46e9c8c55d7a: P2 M Global Theory Et C sec map res  46e9c8c55d7a
-- statement:
--   The P2 M Global Theory Et C sec map res  46e9c8c55d7a construction uses the P2 M Global Theory Et C sec map res  46e9c8c55d7a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTateTwistResolutionTensorFlat.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTateTwistResolutionTensorFlat.lean#L19-L21

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_29.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSheafIsLocallyFlat
import Definitions.hex_5d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFlipSheafComplexPairingStatement
import Definitions.hex_a9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTensorEtaleSheafComplexPairingStatement
import Definitions.hex_bb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFlatComplexPreservesQuasiIsoStatement
import Definitions.hex_94.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorUniversalPropertyStatement
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistMulIsTensorPairingStatement
import Definitions.hex_ee.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTateTwistResolutionTensorFlat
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
open GlobalTheory GlobalTheory.EtC
variable {R : Type} [CommRing R]

theorem P2M_GlobalTheory_EtC_sec_map_res__46e9c8c55d7a {F G : Shv R} (ψ : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U) (z : Sec F U) :
    Sec.map ψ (Sec.res g z) = Sec.res g (Sec.map ψ z) := by sorry

alias «GlobalTheory».«EtC».«sec_map_res'» := P2M_GlobalTheory_EtC_sec_map_res__46e9c8c55d7a
