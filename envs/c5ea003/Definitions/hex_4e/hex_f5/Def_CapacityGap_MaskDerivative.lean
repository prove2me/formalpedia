-- Prove2me | Definitions.hex_4e.hex_f5.Def_CapacityGap_MaskDerivative
-- name    : CapacityGap_MaskDerivative
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:57:35.332427+00:00
-- url     : https://prove2.me/theorems/4ef5fc32-1b47-589b-bb84-0fbeb9ece2c7
-- title:
--   Differentiating the independent mask distribution
-- statement:
--   Differentiating the independent mask distribution. All derivatives here
--   are polynomial identities, including at the endpoints.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/MaskDerivative.lean

import Definitions.hex_de.hex_0f.Def_CapacityGap_Tilt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Differentiating the independent mask distribution. All derivatives here
are polynomial identities, including at the endpoints. -/
namespace Nonadditivity.MaskDerivative
open Finset
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def bit (p : ℝ) (x : Bool) := if x then p else 1-p

def mean (f : (I → Bool) → ℝ) (p : ℝ) :=
  ∑ b, (∏ i, bit p (b i)) * f b

def increment (f : (I → Bool) → ℝ) (i : I) (b : I → Bool) :=
  f (Function.update b i true) - f (Function.update b i false)

 def omitWeight (p : ℝ) (i : I) (b : I → Bool) :=
  ∏ j ∈ univ.erase i, bit p (b j)











end
end Nonadditivity.MaskDerivative


