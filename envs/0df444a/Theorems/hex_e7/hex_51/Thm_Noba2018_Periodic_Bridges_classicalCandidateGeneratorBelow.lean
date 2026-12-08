-- Prove2me | Theorems.hex_e7.hex_51.Thm_Noba2018_Periodic_Bridges_classicalCandidateGeneratorBelow
-- name    : Noba2018.Periodic.Bridges.classicalCandidateGeneratorBelow
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:40:07.567478+00:00
-- url     : https://prove2.me/theorems/e751bf95-0914-5205-8ec6-a375cdd1bf30
-- title:
--   Exact Classical Candidate Generator Below the Barrier
-- statement:
--   The candidate agrees with the scaled harmonic scale function on the left of the evaluation reserve. One-sided generator locality includes the positive barrier itself.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_a1.hex_0d.Thm_Noba2018_Periodic_Bridges_discountedGeneratorOfEqOnLeft
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.classicalCandidateGeneratorBelow {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (hW0 : ∀ t < 0, W t = 0)
    (hW : ContDiffOn ℝ 2 W (Ioi 0)) (hV : ContDiffOn ℝ 2 (vcstar W) (Ioi 0))
    (d : ℝ) (hdFit : scaleDeriv W (classicalBarrier W) = (d : EReal))
    (hH : ∀ x > 0, L.GeneratorIntegrable W x ∧ discountedGenerator L q W x = 0)
    (x : ℝ) (hx : 0 < x) (hxc : x ≤ classicalBarrier W) :
    L.GeneratorIntegrable (vcstar W) x ∧ discountedGenerator L q (vcstar W) x = 0 := by sorry
