-- Prove2me | Theorems.hex_e9.hex_96.Thm_ReciprocityTheory_L2DbarEstimates_F_gm_inner_toLp
-- name    : ReciprocityTheory.L2DbarEstimates.F.gm_inner_toLp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T16:34:35.984314+00:00
-- url     : https://prove2.me/theorems/e9962363-205c-4171-9373-e4028ab9519d
-- title:
--   F: gm inner to Lp
-- statement:
--   The F construction uses the gm inner to Lp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/HormanderEstimate/GmSingleIsTestForm.lean#L309-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/HormanderEstimate/GmSingleIsTestForm.lean#L309-L329

import Definitions.hex_4d.hex_e2.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBackStatement
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_53.hex_2f.Def_ReciprocityTheory_L2DbarEstimates_MinimalSolutions_HilbertLemmas
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_GmSingleIsTestForm
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff
noncomputable section
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M]

theorem ReciprocityTheory.L2DbarEstimates.F.gm_inner_toLp (n : ℕ) (z : M → V n) (ph : M → ℝ) (hph : Measurable ph)
    (u : Lp ℂ 2 (wvol n z ph)) (g : M → ℂ) (hg : MemLp g 2 (wvol n z ph)) :
    ⟪u, hg.toLp g⟫_ℂ = ∫ x, (Real.exp (-ph x) : ℂ) * (conj (u x) * g x) ∂vol n z ∧
      Integrable (fun x => (Real.exp (-ph x) : ℂ) * (conj (u x) * g x)) (vol n z) := by sorry
