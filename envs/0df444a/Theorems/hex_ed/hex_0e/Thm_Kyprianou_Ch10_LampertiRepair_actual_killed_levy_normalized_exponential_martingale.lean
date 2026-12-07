-- Prove2me | Theorems.hex_ed.hex_0e.Thm_Kyprianou_Ch10_LampertiRepair_actual_killed_levy_normalized_exponential_martingale
-- name    : Kyprianou.Ch10.LampertiRepair.actual_killed_levy_normalized_exponential_martingale
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:48:35.831479+00:00
-- url     : https://prove2.me/theorems/ed0e24d1-71e5-55df-9ade-15c609a63238
-- title:
--   Normalized killed Lévy exponential is an original martingale
-- statement:
--   Factor the true future Lévy increment and the independent residual exponential clock against original history.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.actual_killed_levy_normalized_exponential_martingale {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hK : HasKilledLaplaceExponent X kill T)
    (x : ℝ) (hExp : Killing.HasExponentialKilling (X.law x) kill T.killing)
    (q : Time) :
    let V (t : Time) (w : Ω) : ℝ × ℝ :=
      (X.path t w, if (t : Mass) < kill w then (0 : ℝ) else 1)
    let L (t : Time) (w : Ω) : ℝ :=
      if (t : Mass) < kill w then Real.exp (-((q : ℝ)*X.path t w)) else 0
    ∃ F : Filtration Time m,
      (∀ s, F s = MeasurableSpace.comap
        (fun w (r : {a : Time // a ≤ s}) => V r.1 w) inferInstance) ∧
      (∀ t, Integrable (L t) (X.law x)) ∧
      Martingale (fun (t : Time) w => Real.exp (-((t : ℝ)*Mechanism.psi T q)) * L t w) F (X.law x) := by
  sorry
