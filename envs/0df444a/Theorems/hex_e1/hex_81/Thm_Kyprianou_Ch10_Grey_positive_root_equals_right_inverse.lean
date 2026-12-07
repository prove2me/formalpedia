-- Prove2me | Theorems.hex_e1.hex_81.Thm_Kyprianou_Ch10_Grey_positive_root_equals_right_inverse
-- name    : Kyprianou.Ch10.Grey.positive_root_equals_right_inverse
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:11:33.990274+00:00
-- url     : https://prove2.me/theorems/e1811ded-6b28-5fd5-b9ba-6fad86777152
-- title:
--   A positive-rate root equals the first-exceedance right inverse
-- statement:
--   The root itself belongs to the exceedance set. Convexity from zero forces every strictly smaller parameter to have strictly smaller exponent than the positive rate.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Analysis.Convex.Slope

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.positive_root_equals_right_inverse (T : Mechanism.Parameters) (hk : T.killing = 0)
    (q r : Time) (hq : 0 < q) (hr : Mechanism.psi T r = (q : ℝ)) :
    Progeny.rightInverse (Mechanism.psi T) q = (r : Mass) := by sorry
