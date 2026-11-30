-- Prove2me | Theorems.hex_de.hex_19.Thm_Kyprianou_Ch06_Bridges_killedBivariateScalarProjection
-- name    : Kyprianou.Ch06.Bridges.killedBivariateScalarProjection
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:19:49.694073+00:00
-- url     : https://prove2.me/theorems/de193e7d-6002-55ab-a1ab-d584336c36be
-- title:
--   killedBivariateScalarProjection
-- statement:
--   An independently killed bivariate ladder process yields an independently killed scalar subordinator under an additive monotone continuous projection.
-- source:
--   Kyprianou (2006), Chapter 6, cross-chapter interface

import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.killedBivariateScalarProjection {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : NNReal → Ω → NNReal × NNReal)
    (hS : Kyprianou.Ch06.IsBivariateSubordinator P S)
    (p : NNReal × NNReal → ℝ) (hp : Continuous p) (hm : Monotone p)
    (hz : p (0,0) = 0)
    (hd : ∀ a b : NNReal × NNReal, b ≤ a → p (a-b) = p a-p b)
    (T : Ω → NNReal) (hT : Measurable T) (q : ℝ) (hq : 0 < q)
    (hsurv : ∀ t : NNReal, P {w | t < T w} =
      ENNReal.ofReal (Real.exp (-q * (t : ℝ))))
    (hind : IndepFun T (fun w t => S t w) P) :
    Kyprianou.Ch05.IsKilledSubordinator P
      (fun t w => if t = 0 then 0 else p (S t w))
      (fun w => (T w : WithTop NNReal)) q := by
  sorry
