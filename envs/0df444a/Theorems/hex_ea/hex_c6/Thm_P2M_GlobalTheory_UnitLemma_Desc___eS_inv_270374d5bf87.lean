-- Prove2me | Theorems.hex_ea.hex_c6.Thm_P2M_GlobalTheory_UnitLemma_Desc___eS_inv_270374d5bf87
-- name    : P2M_GlobalTheory_UnitLemma_Desc___eS_inv_270374d5bf87
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:15:20.48548+00:00
-- url     : https://prove2.me/theorems/eac65e85-6f27-572c-bd4d-da4628bd6b0d
-- title:
--   P2 M Global Theory Unit Lemma Desc   e S inv 270374d5bf87: P2 M Global Theory Unit Lemma Desc   e S inv 270374d5bf87
-- statement:
--   The P2 M Global Theory Unit Lemma Desc   e S inv 270374d5bf87 construction uses the P2 M Global Theory Unit Lemma Desc   e S inv 270374d5bf87 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TendstoSignedLatticeSumSubNormCharacterMul.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TendstoSignedLatticeSumSubNormCharacterMul.lean#L36-L44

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

theorem P2M_GlobalTheory_UnitLemma_Desc___eS_inv_270374d5bf87 [Fintype ι] {e : ι → B.A} {S : Finset ι} (hP : IsPre B e S) (I : Finset ι) :
    B.σ (eS B e I) = eS B e I := by sorry

alias «GlobalTheory».«UnitLemma».«Desc».«σ_eS_inv» := P2M_GlobalTheory_UnitLemma_Desc___eS_inv_270374d5bf87
