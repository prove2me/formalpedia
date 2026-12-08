-- Prove2me | Theorems.hex_dd.hex_31.Thm_Noba2018_Periodic_Bridges_classicalCandidateGeneratorFromHarmonic
-- name    : Noba2018.Periodic.Bridges.classicalCandidateGeneratorFromHarmonic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:33:15.672124+00:00
-- url     : https://prove2.me/theorems/dd31eefa-c1f3-53a1-a5b3-8f0423a19f71
-- title:
--   Classical candidate is superharmonic above its barrier
-- statement:
--   At each evaluation state compare the true candidate with the scale normalized by its derivative at that state.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_d9.hex_4d.Thm_Noba2018_Periodic_Bridges_classicalAffineScaleGap
import Theorems.hex_3d.hex_2a.Thm_Noba2018_Periodic_Bridges_discountedGeneratorGap
import Theorems.hex_64.hex_69.Thm_AvramDividend_Classical_barrierValue_generatorIntegrable_above
import Theorems.hex_79.hex_ab.Thm_AvramDividend_Classical_vcstar_iteratedDeriv_two_eq_zero_above_cstar
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.classicalCandidateGeneratorFromHarmonic {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (d : ℝ) (hd : 0 < d) (hdFit : scaleDeriv W (classicalBarrier W) = (d : EReal))
    (hGrad : ∀ x > classicalBarrier W, d ≤ deriv W x)
    (hW1 : ∀ x > 0, DifferentiableAt ℝ W x)
    (hW2 : ∀ x > classicalBarrier W, 0 ≤ iteratedDeriv 2 W x)
    (hMono : MonotoneOn (deriv W) (Ioi (classicalBarrier W)))
    (hH : ∀ x > 0, L.GeneratorIntegrable W x ∧ discountedGenerator L q W x = 0) :
    ∀ x > classicalBarrier W, L.GeneratorIntegrable (vcstar W) x ∧
      discountedGenerator L q (vcstar W) x ≤ 0 := by sorry
