-- Prove2me | Theorems.hex_ff.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_chart_data_eda563a0276b
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_chart_data_eda563a0276b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:54:10.924292+00:00
-- url     : https://prove2.me/theorems/ff1bcb71-6f81-5aef-abbd-aed29d52fdc2
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot chart data eda563a0276b: P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot chart data eda563a0276b
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot chart data eda563a0276b construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot chart data eda563a0276b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L118-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L118-L206

import Mathlib
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_54.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOneQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
variable {U : Type} [TopologicalSpace U]
variable {X : EmbDatum 1} (Z : ZeroDatum X)

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_chart_data_eda563a0276b {m : ℕ} {F : Fin X.A.n → X.U → ℂ}
    (hF : F ∈ topSections X.A X.L₂ X.L (1 + (m + 1))) (hfil : IsFil X.A Z.s F m)
    {x₀ : X.U} (hx₀ : x₀ ∈ zeroSet X.A Z.s) :
    ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q (coordFin1 (X.A.chart (chartIdx X.A x₀) x₀)) ∧
      (∀ᶠ x in 𝓝 x₀, F (chartIdx X.A x₀) x =
        Z.s 0 (chartIdx X.A x₀) x ^ m * Q (coordFin1 (X.A.chart (chartIdx X.A x₀) x))) ∧
      ∀ᶠ x in 𝓝[≠] x₀, Z.s 0 (chartIdx X.A x₀) x ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionDimOneQuot».«chart_data» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_chart_data_eda563a0276b
