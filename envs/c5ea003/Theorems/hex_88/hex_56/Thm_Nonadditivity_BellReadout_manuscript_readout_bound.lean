-- Prove2me | Theorems.hex_88.hex_56.Thm_Nonadditivity_BellReadout_manuscript_readout_bound
-- name    : Nonadditivity.BellReadout.manuscript_readout_bound
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:02:16.101331+00:00
-- url     : https://prove2.me/theorems/8856c340-9890-573e-9c0e-9dfb7995b298
-- title:
--   The paper's Bell ensemble achieves its stated one-use information if the
-- statement:
--   The paper's Bell ensemble achieves its stated one-use information if the
--   flagged output matrices have the indicated Bell-label displacement law. The
--   distribution of the reported lists is arbitrary.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/BellReadout.lean#L241-L290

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



section DisplacementNoise

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [AddCommGroup A]







end DisplacementNoise




variable {m p h : ℕ} [NeZero p]

theorem Nonadditivity.BellReadout.manuscript_readout_bound {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (T : KrausChannel d (((Fin m → Bool) × S) × (Fin m → ZMod p)) K)
    (input : (Fin m → ZMod p) → DensityMatrix d)
    (U : unitary (Matrix (((Fin m → Bool) × S) × (Fin m → ZMod p))
      (((Fin m → Bool) × S) × (Fin m → ZMod p)) ℂ))
    (retention : ℝ) (pr : S → ℝ) (hpr : ∑ s, pr s = 1)
    (H : S → Fin m → Finset (ZMod p)) (hh : 0 < h) (hH : ∀ s i, (H s i).card = h)
    (hout : ∀ a, (T.output (input a)).matrix = (U : Matrix _ _ ℂ) *
      Matrix.diagonal (fun x : ((Fin m → Bool) × S) × (Fin m → ZMod p) =>
      ((maskMass retention x.1.1 * pr x.1.2 *
        Bell.uniformOn (noiseSupport (H x.1.2) x.1.1) (x.2-a) : ℝ) : ℂ)) *
      (star U : Matrix _ _ ℂ)) :
    (m : ℝ) * retention * Real.log ((p : ℝ)/h) ≤ T.holevo := by sorry
