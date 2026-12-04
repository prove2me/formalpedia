-- Prove2me | Theorems.hex_f4.hex_dd.Thm_GlobalTheory_FullRankCoinv_mem_augRk_of_fibre_eq_zero
-- name    : GlobalTheory.FullRankCoinv.mem_augRk_of_fibre_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:26:30.616801+00:00
-- url     : https://prove2.me/theorems/f4dd4aee-e014-5a8a-9ff7-06f61fee6efb
-- title:
--   Full Rank Coinv: mem aug Rk of fibre eq zero
-- statement:
--   The Full Rank Coinv construction uses the mem aug Rk of fibre eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankZetaKernel.lean#L23-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankZetaKernel.lean#L23-L39

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_08.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastColsVal
import Definitions.hex_b8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableFullRankZetaStatement
import Definitions.hex_f6.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenUnitMinorSetStatement
import Definitions.hex_07.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankEqOfUnitMinorStatement
import Definitions.hex_d1.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralGroupOfUnitMinorStableStatement
import Definitions.hex_41.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitMinorStableIntegralGroupStatement
import Definitions.hex_7a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitMinorTranslateStatement
import Definitions.hex_2d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankNormalFormOrbitStatement
import Definitions.hex_82.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenCoverFiniteTranslatesSupportStatement
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClopenIntegrabilityFullRankOrbitStatement
import Definitions.hex_94.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCharacterOrbitalIntegralStableStatement
import Definitions.hex_75.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankZetaKernel
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitFlip
open scoped Matrix
open GlobalTheory GlobalTheory.FullRankCoinv

theorem GlobalTheory.FullRankCoinv.mem_augRk_of_fibre_eq_zero : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [MeasurableSpace k] [BorelSpace k] (n d : ℕ) (ν : kˣ →* ℂˣ), n ≤ d → GlobalTheory.SmGL.IsSmoothChar ν →
    ∀ Ψ ∈ GlobalTheory.FullRankCoinv.fullRk k n d,
    (∀ h : GL (Fin d) k, smallF (haarVol (GlobalTheory.SplitWeil.KO k (Fin n))) ν Ψ (GlobalTheory.FullRankCoinv.Y0 k n d * h.val) = 0) →
      Ψ ∈ GlobalTheory.FullRankCoinv.augRk n d ν := by sorry
