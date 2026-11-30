-- Prove2me | Theorems.hex_f1.hex_87.Thm_GlobalTheory_T_leftQuotientCovolume_withDensity_unfold_subgroup
-- name    : GlobalTheory.T.leftQuotientCovolume_withDensity_unfold_subgroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:42:41.022209+00:00
-- url     : https://prove2.me/theorems/f187125d-5cea-57b9-8e06-f971386340cf
-- title:
--   T: left Quotient Covolume with Density unfold subgroup
-- statement:
--   The T construction uses the left Quotient Covolume with Density unfold subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LeftQuotientCovolumeWithDensityUnfoldSubgroupStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LeftQuotientCovolumeWithDensityUnfoldSubgroupStatement.lean#L6-L7

import Mathlib
import Definitions.hex_dd.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeWithDensityUnfoldSubgroup
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_f8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeWithDensityUnfoldSubgroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.leftQuotientCovolume_withDensity_unfold_subgroup : ∀ (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] (j : H →* G), Topology.IsClosedEmbedding j → ∀ (Γ : Subgroup H) [DiscreteTopology Γ] (Φ b : G → ENNReal), Measurable Φ → Measurable b → (∀ h g, Φ (j h * g) = Φ g) → (∀ g, ∫⁻ h, b (j h * g) ∂ν = 1) → covol ((Γ.map j : Subgroup G) : Set G) (μ.withDensity Φ) Set.univ = covol (Γ : Set H) ν Set.univ * ∫⁻ g, Φ g * b g ∂μ := by sorry
