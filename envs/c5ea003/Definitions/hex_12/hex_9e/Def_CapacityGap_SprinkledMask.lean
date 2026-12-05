-- Prove2me | Definitions.hex_12.hex_9e.Def_CapacityGap_SprinkledMask
-- name    : CapacityGap_SprinkledMask
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:58:04.327126+00:00
-- url     : https://prove2.me/theorems/129e938b-7cef-5ec2-8bd8-0fd066364100
-- title:
--   Two independent mask draws with a core completed after the first draw
-- statement:
--   Two independent mask draws with a core completed after the first draw.
--   Both the near-contact gain and the enlarged singleton cost retain uniform
--   finite bounds in the number of original tensor coordinates.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SprinkledMask.lean

import Definitions.hex_4d.hex_12.Def_CapacityGap_Contact
import Definitions.hex_4e.hex_f5.Def_CapacityGap_MaskDerivative
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Two independent mask draws with a core completed after the first draw.
Both the near-contact gain and the enlarged singleton cost retain uniform
finite bounds in the number of original tensor coordinates. -/
noncomputable section
namespace Nonadditivity.SprinkledMask
open MaskDerivative Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool

def joinMask (b c : Mask) : Mask := fun i => b i || c i







def sprinkled (f : Mask → ℝ) (core : Mask → Mask) (l s : ℝ) :=
  mean (fun b => mean (fun c => f (joinMask (core b) c)) s) l









end Nonadditivity.SprinkledMask


