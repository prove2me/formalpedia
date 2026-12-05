-- Prove2me | Theorems.hex_21.hex_6d.Thm_Nonadditivity_SprinkledMask_convex
-- name    : Nonadditivity.SprinkledMask.convex
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:27:12.986979+00:00
-- url     : https://prove2.me/theorems/216d559a-f966-5acb-a6d4-d2da58fe2fb8
-- title:
--   Nonnegative mixed increments on distinct coordinates imply convexity in the probability of adding independent random coordinates
-- statement:
--   Nonnegative mixed increments on distinct coordinates imply convexity in the probability of adding independent random coordinates.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SprinkledMask.lean#L49-L63

import Definitions.hex_12.hex_9e.Def_CapacityGap_SprinkledMask
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Two independent mask draws with a core completed after the first draw.
Both the near-contact gain and the enlarged singleton cost retain uniform
finite bounds in the number of original tensor coordinates. -/

open Nonadditivity
open Nonadditivity.SprinkledMask
open MaskDerivative Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool

theorem Nonadditivity.SprinkledMask.convex (f : Mask → ℝ) (core : Mask → Mask) (l : ℝ) (hl : l∈Set.Icc 0 1)
    (h : ∀ i j c, i≠j → 0 ≤ increment (increment f i) j c) :
    ConvexOn ℝ (Set.Icc 0 1) (sprinkled f core l) := by sorry
