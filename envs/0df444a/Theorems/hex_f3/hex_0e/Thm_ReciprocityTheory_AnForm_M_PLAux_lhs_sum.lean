-- Prove2me | Theorems.hex_f3.hex_0e.Thm_ReciprocityTheory_AnForm_M_PLAux_lhs_sum
-- name    : ReciprocityTheory.AnForm.M.PLAux.lhs_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:41:08.651604+00:00
-- url     : https://prove2.me/theorems/f30e570f-b6ce-568a-8ca7-f11f1916d917
-- title:
--   PLAux: lhs sum
-- statement:
--   The PLAux construction uses the lhs sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PotentialTheory/MIntSumCont.lean#L64-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PotentialTheory/MIntSumCont.lean#L64-L153

import Definitions.hex_a6.hex_40.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsCompatChartChart
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_d2.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MIntSumCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.M.PLAux
open MeasureTheory FinHolAtlas Filter Topology
open ReciprocityTheory.AnForm.A (hypInclAt densHypAt)
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]

theorem ReciprocityTheory.AnForm.M.PLAux.lhs_sum (A : FinHolAtlas (e + 1) X) (L : LocPot X) (s : X → X → ℂ)
    (hℓ : ∀ Φ' : Fin (e + 1) → LocPot X, (∀ i, IsPotential A (Φ' i)) →
      MIntegrable A Φ' (logNormSec L s))
    (Φ : Fin e → LocPot X) (hΦ : ∀ k, IsPotential A (Φ k)) {ι : Type} (t : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ j, A.Smooth (f j)) :
    mInt A (Fin.cons (LocPot.ofFun fun p => ∑ j ∈ t, f j p) Φ) (logNormSec L s) =
      ∑ j ∈ t, mInt A (Fin.cons (LocPot.ofFun (f j)) Φ) (logNormSec L s) := by sorry
