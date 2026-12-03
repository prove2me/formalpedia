-- Prove2me | Theorems.hex_f0.hex_e2.Thm_GlobalTheory_LogNormPullbackBound_interior_zero_eq_empty
-- name    : GlobalTheory.LogNormPullbackBound.interior_zero_eq_empty
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T02:26:54.133157+00:00
-- url     : https://prove2.me/theorems/f0e2028e-457c-5328-8898-01ae7216b5ed
-- title:
--   Log Norm Pullback Bound: interior zero eq empty
-- statement:
--   The Log Norm Pullback Bound construction uses the interior zero eq empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncPullbackSectionBound.lean#L72-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncPullbackSectionBound.lean#L72-L104

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_33.hex_3d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasure
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_01.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableAbsLogNormSection
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphic
import Definitions.hex_a8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncPullbackSectionBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.LogNormPullbackBound
noncomputable section
variable {d n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem GlobalTheory.LogNormPullbackBound.interior_zero_eq_empty (A : FinHolAtlas d X) (B : FinHolAtlas n Y) (μ : Y → X)
    (hμ : HoloMap B A μ) (L : LocPot X) (s : X → X → ℂ) (hs : IsSection A L s) {r : ℕ}
    (m₀ : Fin r → ℕ) (W : Fin r → Set Y)
    (hsnc : IsSNC B (L.pullback μ hμ.1) (fun y z => s (μ y) (μ z)) m₀ W) :
    interior {y | s (μ y) (μ y) = 0} = ∅ := by sorry
