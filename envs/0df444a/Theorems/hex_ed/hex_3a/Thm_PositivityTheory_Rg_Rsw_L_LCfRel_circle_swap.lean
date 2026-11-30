-- Prove2me | Theorems.hex_ed.hex_3a.Thm_PositivityTheory_Rg_Rsw_L_LCfRel_circle_swap
-- name    : PositivityTheory.Rg.Rsw.L.LCfRel.circle_swap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:31:52.2228+00:00
-- url     : https://prove2.me/theorems/ed3a53b0-aba6-5881-a737-81f68315c577
-- title:
--   LCf Rel: circle swap
-- statement:
--   The LCf Rel construction uses the circle swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LCfRelA.lean#L14-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LCfRelA.lean#L14-L34

import Mathlib
import Definitions.hex_2f.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LCfRelA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric Complex
open scoped Topology NNReal ENNReal Real
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LCfRel
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

theorem PositivityTheory.Rg.Rsw.L.LCfRel.circle_swap (ν : Measure X) [IsFiniteMeasure ν] (f : ℂ → X → ℂ) (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hf : ContinuousOn (fun p : ℂ × X => f p.1 p.2) (sphere c R ×ˢ Set.univ)) {M : ℝ}
    (hM : ∀ z ∈ sphere c R, ∀ x, ‖f z x‖ ≤ M) :
    (∮ z in C(c, R), ∫ x, f z x ∂ν) = ∫ x, (∮ z in C(c, R), f z x) ∂ν := by sorry
