-- Prove2me | Theorems.hex_e7.hex_9a.Thm_P2M_GlobalTheory_QLogTangent_smodEq_iff__00d3b5f41020
-- name    : P2M_GlobalTheory_QLogTangent_smodEq_iff__00d3b5f41020
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:42:14.545563+00:00
-- url     : https://prove2.me/theorems/e79ac093-9096-5baf-af82-ba08a10de5d1
-- title:
--   P2 M Global Theory QLog Tangent smod Eq iff  00d3b5f41020: P2 M Global Theory QLog Tangent smod Eq iff  00d3b5f41020
-- statement:
--   The P2 M Global Theory QLog Tangent smod Eq iff  00d3b5f41020 construction uses the P2 M Global Theory QLog Tangent smod Eq iff  00d3b5f41020 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupDualTangentOfQuasiLogarithm.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupDualTangentOfQuasiLogarithm.lean#L18-L20

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_39.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffNmul
import Definitions.hex_85.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryOneSubstOfEndomorphism
import Definitions.hex_64.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffUpNmul
import Definitions.hex_2f.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHausdorffOfProjective
import Definitions.hex_69.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvAtNmulPowSelf
import Definitions.hex_ee.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteRingOfModule
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdSubOfDUnitEq
import Definitions.hex_ad.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupDualTangentOfQuasiLogarithm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QLogTangent

theorem P2M_GlobalTheory_QLogTangent_smodEq_iff__00d3b5f41020 {O : Type} [CommRing O] (p : O) (n : ℕ) (x y : O) :
    x ≡ y [SMOD (Ideal.span {p} ^ n • ⊤ : Submodule O O)] ↔ p ^ n ∣ x - y := by sorry

alias «GlobalTheory».«QLogTangent».«smodEq_iff'» := P2M_GlobalTheory_QLogTangent_smodEq_iff__00d3b5f41020
