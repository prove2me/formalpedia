-- Prove2me | Theorems.hex_f4.hex_a6.Thm_Noba2021_Bridges_barrierWidthRawSqueeze
-- name    : Noba2021.Bridges.barrierWidthRawSqueeze
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:17:52.52742+00:00
-- url     : https://prove2.me/theorems/f4a63266-59c7-5608-b8fe-d573f042a770
-- title:
--   Exact two-width discounted regulator inequalities
-- statement:
--   On the original coupled Lévy model, average the pathwise episode bounds and identify their geometric sums. The finite expected cash difference is the exact normalized regulator discount.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_a3.hex_aa.Thm_Noba2021_Bridges_modelAlternatingCountMoments
import Theorems.hex_82.hex_68.Thm_Noba2021_Bridges_modelCanonicalEpisodeSpecification
import Theorems.hex_fa.hex_3c.Thm_Noba2021_Bridges_canonicalPairedWidthCountSqueeze
import Theorems.hex_d2.hex_51.Thm_Noba2021_Bridges_barrierTimeZeroClip
import Theorems.hex_97.hex_9f.Thm_Noba2021_Bridges_expectedDiscountFromEpisodeBounds
import Theorems.hex_a5.hex_88.Thm_Noba2021_Bridges_expectedDiscountedCashDifference
import Theorems.hex_df.hex_de.Thm_Noba2021_barrier_perturbation
import Theorems.hex_34.hex_48.Thm_Noba2021_lemma3_2
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.barrierWidthRawSqueeze {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Base M) (q x a b : ℝ) (hq : 0<q) (ha : 0<a) (hab : a<b) :
    let den (u : ℝ) := 1-nu M q u*nuX M q 0 u
    let l (u : ℝ) := nuX M q x u/den u
    let r (u : ℝ) := nuX M q x u*nu M q u/den u
    l b ≤ (VL M q x a-VL M q x b)/(b-a) ∧ (VL M q x a-VL M q x b)/(b-a) ≤ l a ∧
    r b ≤ (VR M q x a-VR M q x b)/(b-a) ∧ (VR M q x a-VR M q x b)/(b-a) ≤ r a := by sorry
