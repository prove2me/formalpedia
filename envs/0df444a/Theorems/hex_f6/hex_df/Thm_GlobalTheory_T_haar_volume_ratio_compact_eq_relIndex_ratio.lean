-- Prove2me | Theorems.hex_f6.hex_df.Thm_GlobalTheory_T_haar_volume_ratio_compact_eq_relIndex_ratio
-- name    : GlobalTheory.T.haar_volume_ratio_compact_eq_relIndex_ratio
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:30:42.783313+00:00
-- url     : https://prove2.me/theorems/f6df1773-b0a2-5dff-b159-2619acb070cb
-- title:
--   T: haar volume ratio compact eq rel Index ratio
-- statement:
--   The T construction uses the haar volume ratio compact eq rel Index ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HaarVolumeRatioCompactEqRelIndexRatioStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HaarVolumeRatioCompactEqRelIndexRatioStatement.lean#L8-L9

import Mathlib
import Definitions.hex_43.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HaarVolumeRatioCompactEqRelIndexRatio
import Mathlib
import Definitions.hex_0d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtXCastAdd
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
import Definitions.hex_25.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HaarVolumeRatioCompactEqRelIndexRatioStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.VolBridge
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.haar_volume_ratio_compact_eq_relIndex_ratio : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure] (A B : Subgroup G), IsOpen ((A ⊓ B : Subgroup G) : Set G) → IsCompact (A : Set G) → IsCompact (B : Set G) → (μ (A : Set G)).toReal / (μ (B : Set G)).toReal = (B.relIndex A : ℝ) / (A.relIndex B : ℝ) := by sorry
