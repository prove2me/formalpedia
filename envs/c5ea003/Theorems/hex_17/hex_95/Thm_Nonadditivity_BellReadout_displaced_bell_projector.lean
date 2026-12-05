-- Prove2me | Theorems.hex_17.hex_95.Thm_Nonadditivity_BellReadout_displaced_bell_projector
-- name    : Nonadditivity.BellReadout.displaced_bell_projector
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:02:06.080961+00:00
-- url     : https://prove2.me/theorems/1795e7d7-a7b4-5bff-812a-548bdea09490
-- title:
--   Projective phases disappear in the Bell density matrix, leaving the
-- statement:
--   Projective phases disappear in the Bell density matrix, leaving the
--   translated Bell label as the entire output of the two displacement branches.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/BellReadout.lean#L60-L83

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

theorem Nonadditivity.BellReadout.displaced_bell_projector {d G : Type*} [Fintype d] [AddCommGroup G]
    (W : G → Matrix d d ℂ) (phase : G → G → ℂ)
    (hadd : ∀ u v, W u * W v = phase u v • W (u + v))
    (hadj : ∀ u, (W u)ᴴ = W (-u)) (hphase : ∀ u v, Complex.normSq (phase u v) = 1)
    (a y z : G) (c : ℂ) :
    let A := (W y) ⊗ₖ ((W z).map (starRingEnd ℂ))
    let ψ := fun b => c • Flagged.bellAmplitude (W b)
    A * Matrix.vecMulVec (ψ a) (star (ψ a)) * Aᴴ =
      Matrix.vecMulVec (ψ (a+y-z)) (star (ψ (a+y-z))) := by sorry
