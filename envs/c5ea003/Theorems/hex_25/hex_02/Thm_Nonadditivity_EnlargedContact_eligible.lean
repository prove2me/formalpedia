-- Prove2me | Theorems.hex_25.hex_02.Thm_Nonadditivity_EnlargedContact_eligible
-- name    : Nonadditivity.EnlargedContact.eligible
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:16:30.044541+00:00
-- url     : https://prove2.me/theorems/250265d0-d7f2-52ce-93cd-237d724db1bd
-- title:
--   Eligible means outside both the chosen core and the added set
-- statement:
--   Eligible means outside both the chosen core and the added set.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/EnlargedContact.lean#L17-L43

import Definitions.hex_12.hex_9e.Def_CapacityGap_SprinkledMask
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Explicit enlarged-mask secants at finite blocklength. -/

open Nonadditivity
open MaskDerivative SprinkledMask Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool

theorem Nonadditivity.EnlargedContact.eligible (f : Mask → ℝ) (core : Mask → Mask) (l s : ℝ) :
    mean (fun b => mean (fun c => ∑ i, if (joinMask (core b) c) i then 0 else
        f (Function.update (joinMask (core b) c) i true) - f (joinMask (core b) c)) s) l =
      (1-s)*deriv (sprinkled f core l) s := by sorry
