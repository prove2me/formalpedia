-- Prove2me | Theorems.hex_f9.hex_c9.Thm_GlobalTheory_VolRatio_relIndex_mul_measure_sub
-- name    : GlobalTheory.VolRatio.relIndex_mul_measure_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:41.806647+00:00
-- url     : https://prove2.me/theorems/f9c9a08c-8641-5102-8681-babbb2088c3f
-- title:
--   Vol Ratio: rel Index mul measure sub
-- statement:
--   The Vol Ratio construction uses the rel Index mul measure sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HaarVolumeRatioCompactEqRelIndexRatio.lean#L9-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HaarVolumeRatioCompactEqRelIndexRatio.lean#L9-L41

import Mathlib
import Definitions.hex_0d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtXCastAdd
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
import Definitions.hex_43.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HaarVolumeRatioCompactEqRelIndexRatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.VolBridge
open scoped Pointwise ENNReal
open GlobalTheory GlobalTheory.VolRatio

theorem GlobalTheory.VolRatio.relIndex_mul_measure_sub {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (H L : Subgroup G) (hHL : H ≤ L) [(H.subgroupOf L).FiniteIndex]
    (hH : MeasurableSet (H : Set G)) (μ : Measure G) [μ.IsMulLeftInvariant] :
    (H.relIndex L : ENNReal) * μ H = μ L := by sorry
