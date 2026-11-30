-- Prove2me | Theorems.hex_db.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FourB_fubiniStudyCover_levi_nonneg_3c5790529bb6
-- name    : P2M_GroundTheory_Heights__Heights_FourB_fubiniStudyCover_levi_nonneg_3c5790529bb6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:17:00.532145+00:00
-- url     : https://prove2.me/theorems/dbc6a99c-1fbd-5263-b9d1-8aa80d89045e
-- title:
--   P2 M Ground Theory Heights  Heights Four B fubini Study Cover levi nonneg 3c5790529bb6: P2 M Ground Theory Heights  Heights Four B fubini Study Cover levi nonneg 3c5790529bb6
-- statement:
--   The P2 M Ground Theory Heights  Heights Four B fubini Study Cover levi nonneg 3c5790529bb6 construction uses the P2 M Ground Theory Heights  Heights Four B fubini Study Cover levi nonneg 3c5790529bb6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LocalDensities/PFubiniStudyCoverMass.lean#L50-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LocalDensities/PFubiniStudyCoverMass.lean#L50-L64

import Mathlib
import Definitions.hex_d7.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_Statements
import Definitions.hex_df.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsFSDensity
import Definitions.hex_57.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsChartPartition
import Definitions.hex_18.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsCoverInt
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_0e.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyCoverMass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FourB_fubiniStudyCover_levi_nonneg_3c5790529bb6 (hFS : FubiniStudyChartDensity.Statement) {e : ℕ} {X : Type}
    [TopologicalSpace X] {A : FinHolAtlas e X} {P : LocPot X} {q : X → Fin e → ℂ} {M₀ : Set X}
    {Δ : Set (Fin e → ℂ)} {d : ℕ} (hH : FubiniStudyCoverMass.Hyp A P q M₀ Δ d) (x : X)
    (j : Fin A.n) {y : Fin e → ℂ} (hy : y ∈ (A.chart j).target)
    (hx : (A.chart j).symm y ∈ P.U x) (hm : (A.chart j).symm y ∈ M₀) (w : Fin e → ℂ) :
    0 ≤ levi (P.φ x ∘ (A.chart j).symm) y w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FourB».«fubiniStudyCover_levi_nonneg» := P2M_GroundTheory_Heights__Heights_FourB_fubiniStudyCover_levi_nonneg_3c5790529bb6
