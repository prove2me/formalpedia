-- Prove2me | Theorems.hex_72.hex_d4.Thm_Nonadditivity_BellReadout_holevo_ge_flagged_additive
-- name    : Nonadditivity.BellReadout.holevo_ge_flagged_additive
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:02:15.976283+00:00
-- url     : https://prove2.me/theorems/72d4509e-2705-59e6-8418-e43b979f7f95
-- title:
--   A flag-independent uniform input achieves the conditional entropy deficit
-- statement:
--   A flag-independent uniform input achieves the conditional entropy deficit
--   of every finite additive readout in a fixed unitary basis. Here `q` is the
--   flag law and `noise f` is the conditional displacement law for flag `f`.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/BellReadout.lean#L100-L171

import Definitions.hex_c2.hex_eb.Def_CapacityGap_BellReadout
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Holevo information of flagged additive Bell readouts

In a common readout basis, the flag and displaced Bell label form a classical
pair. The proof takes the entropy of the actual output density matrices and
constructs the uniform input ensemble in the supremum defining Holevo information.
All logarithms in this module are natural. -/



open scoped Matrix BigOperators Kronecker

open Nonadditivity
open Nonadditivity.BellReadout

open Entropy Channels StateEnsembles











variable {G F d K : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  [Fintype F] [DecidableEq F] [Nonempty F] [Fintype d] [DecidableEq d] [Fintype K]

theorem Nonadditivity.BellReadout.holevo_ge_flagged_additive
    (T : KrausChannel d (F × G) K) (input : G → DensityMatrix d)
    (U : unitary (Matrix (F × G) (F × G) ℂ))
    (q : F → ℝ) (noise : F → G → ℝ) (hq : ∑ f, q f = 1)
    (hn : ∀ f, ∑ y, noise f y = 1)
    (hout : ∀ a, (T.output (input a)).matrix =
      (U : Matrix _ _ ℂ) * Matrix.diagonal (fun x : F × G =>
        ((q x.1 * noise x.1 (x.2-a) : ℝ) : ℂ)) * (star U : Matrix _ _ ℂ)) :
    Real.log (Fintype.card G) - ∑ f, q f * shannon (noise f) ≤ T.holevo := by sorry
