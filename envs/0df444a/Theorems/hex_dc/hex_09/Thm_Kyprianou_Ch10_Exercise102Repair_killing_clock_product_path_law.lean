-- Prove2me | Theorems.hex_dc.hex_09.Thm_Kyprianou_Ch10_Exercise102Repair_killing_clock_product_path_law
-- name    : Kyprianou.Ch10.Exercise102Repair.killing_clock_product_path_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T01:33:18.215748+00:00
-- url     : https://prove2.me/theorems/dc09a95a-e2f2-54ea-9525-4ecb44c86a57
-- title:
--   An independent exponential killing time gives the canonical path and clock product law
-- statement:
--   Determine the clock measure by its finite tails and transfer the independent pair without altering the observed path.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.Exercise102Repair.killing_clock_product_path_law {Ω : Type} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (x : ℝ) (q : Time) (hq : 0 < q)
    (e : Ω → Mass) (he : AEMeasurable e (X.law x))
    (hExp : Killing.HasExponentialKilling (X.law x) e q)
    (hI : IndependentKilling X e) :
    (X.law x).map (fun w => ((fun t : Time => X.path t w),e w)) =
       ((X.law x).prod (expMeasure (q : ℝ))).map
         (fun p : Ω × ℝ => ((fun t : Time => X.path t p.1),(Real.toNNReal p.2 : Mass))) := by sorry
