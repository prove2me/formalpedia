-- Prove2me | Theorems.hex_fe.hex_67.Thm_GlobalTheory_CompanionTheory_LkSegExists_hasFiniteLength_prodIrr
-- name    : GlobalTheory.CompanionTheory.LkSegExists.hasFiniteLength_prodIrr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:11:28.58448+00:00
-- url     : https://prove2.me/theorems/fe67cdde-798b-5011-b129-b31bc11102ca
-- title:
--   Lk Seg Exists: has Finite Length prod Irr
-- statement:
--   The Lk Seg Exists construction uses the has Finite Length prod Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SquareIntegrableSegments/SegmentSubquotients/ExistsSegmentRepresentation.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SquareIntegrableSegments/SegmentSubquotients/ExistsSegmentRepresentation.lean#L17-L23

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_ca.hex_35.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentSubquotients_ExistsSocleSegmentProductStatement
import Definitions.hex_9f.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientSegmentProductEquivStatement
import Definitions.hex_36.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosocleOfContragredientSocle
import Definitions.hex_43.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SocleOfMultiplicityOne
import Definitions.hex_29.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicInductionFiniteLength
import Definitions.hex_33.hex_f8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentSubquotients_ExistsSegmentRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LkSegExists

theorem GlobalTheory.CompanionTheory.LkSegExists.hasFiniteLength_prodIrr {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) {h N : ℕ} (x : Fin h → IrrGL k)
    (hd : ∑ a, (x a).1 = N) : HasFiniteLength (prodIrr x hd) := by sorry
