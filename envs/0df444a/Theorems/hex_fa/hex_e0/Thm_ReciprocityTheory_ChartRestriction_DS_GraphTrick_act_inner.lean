-- Prove2me | Theorems.hex_fa.hex_e0.Thm_ReciprocityTheory_ChartRestriction_DS_GraphTrick_act_inner
-- name    : ReciprocityTheory.ChartRestriction.DS.GraphTrick.act_inner
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:27:59.354911+00:00
-- url     : https://prove2.me/theorems/fae01506-dc30-503a-a1e2-c322c5d9224b
-- title:
--   Graph Trick: act inner
-- statement:
--   The Graph Trick construction uses the act inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SqIntA.lean#L68-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SqIntA.lean#L68-L74

import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_73.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SqIntA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.GraphTrick
variable {G : Type*} [Group G] [MeasurableSpace G] {μ : Measure G}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ρ : G → (H →L[ℂ] H)) (hR : ∀ h : G, MeasurePreserving (fun g => g * h) μ μ)
variable {ρ}

theorem ReciprocityTheory.ChartRestriction.DS.GraphTrick.act_inner (hiso : ∀ g v, ‖ρ g v‖ = ‖v‖) (h : G) (p q : WithLp 2 (H × Lp ℂ 2 μ)) :
    ⟪act ρ hR h p, act ρ hR h q⟫_ℂ = ⟪p, q⟫_ℂ := by sorry
