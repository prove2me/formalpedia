-- Prove2me | Theorems.hex_f3.hex_2c.Thm_GlobalTheory_UnitLemma_Desc_eS_mul_self_inv
-- name    : GlobalTheory.UnitLemma.Desc.eS_mul_self_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:15:31.932877+00:00
-- url     : https://prove2.me/theorems/f32c1393-dced-5bcc-8f6b-5f7ddaa85919
-- title:
--   Desc: e S mul self inv
-- statement:
--   The Desc construction uses the e S mul self inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TendstoSignedLatticeSumSubNormCharacterMul.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TendstoSignedLatticeSumSubNormCharacterMul.lean#L26-L34

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_bc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DltEqZero
import Definitions.hex_be.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlternatingDifferenceTermWindowStatement
import Definitions.hex_d8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoBadWindowDivRhoStatement
import Definitions.hex_ef.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteStableLatticesDifferenceTermNeZeroStatement
import Definitions.hex_46.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SignedInvolutionStableLatticeSumMulFixedUnitStatement
import Definitions.hex_a0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLatticeIdempotentPositionInvolutionStableStatement
import Definitions.hex_10.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoSignedLatticeSumSubNormCharacterMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Desc Polynomial Filter Topology
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Desc
variable {K : UQ} (B : InvAlg K) {ι : Type}

theorem GlobalTheory.UnitLemma.Desc.eS_mul_self_inv [Fintype ι] {e : ι → B.A} (he : CompleteOrthogonalIdempotents e) (I : Finset ι) :
    eS B e I * eS B e I = eS B e I := by sorry
