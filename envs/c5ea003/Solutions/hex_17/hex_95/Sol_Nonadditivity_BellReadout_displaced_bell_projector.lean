-- Prove2me | solution 1 for Nonadditivity.BellReadout.displaced_bell_projector
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:06:49.975915+00:00
-- url     : https://prove2.me/submissions/406c6204-ce3c-45a2-97bc-3f9d523a1ff3

import Definitions.hex_01.hex_c3.Def_Nonadditivity_BellOutput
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
import Definitions.hex_e7.hex_ca.Def_CapacityGap_Flagged

/-! # Classical flags for random-unitary Kraus channels

When a Kraus outcome is sampled, the channel stores its reported label in an
orthogonal output register. Different outcomes may carry the same label. -/

noncomputable section

open scoped Matrix BigOperators Kronecker ComplexConjugate

namespace Nonadditivity.Flagged

open Channels

variable {d F K : Type*} [Fintype d] [DecidableEq d] [Fintype F] [DecidableEq F] [Fintype K]




































section Manuscript

variable {ι : Type*} [Fintype ι] [DecidableEq ι]













end Manuscript

end Nonadditivity.Flagged

end

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/





/-!
# Concrete normalized Bell states and conjugate-unitary invariance

The Bell vectors and density matrices below are actual finite complex
vectors and positive trace-one matrices. No Bell entropy estimate is
postulated.
-/

noncomputable section

namespace Nonadditivity.BellOutput

open Nonadditivity.Entropy
open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]






























end Nonadditivity.BellOutput

namespace Nonadditivity.BellOutput

open Nonadditivity.Entropy Nonadditivity.Channels
open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]












































end Nonadditivity.BellOutput

end

/-! # Holevo information of flagged additive Bell readouts

In a common readout basis, the flag and displaced Bell label form a classical
pair. The proof takes the entropy of the actual output density matrices and
constructs the uniform input ensemble in the supremum defining Holevo information.
All logarithms in this module are natural. -/



open scoped Matrix BigOperators Kronecker

open Nonadditivity
open Nonadditivity.BellReadout

open Entropy Channels StateEnsembles

theorem solution {d G : Type*} [Fintype d] [AddCommGroup G]
    (W : G → Matrix d d ℂ) (phase : G → G → ℂ)
    (hadd : ∀ u v, W u * W v = phase u v • W (u + v))
    (hadj : ∀ u, (W u)ᴴ = W (-u)) (hphase : ∀ u v, Complex.normSq (phase u v) = 1)
    (a y z : G) (c : ℂ) :
    let A := (W y) ⊗ₖ ((W z).map (starRingEnd ℂ))
    let ψ := fun b => c • Flagged.bellAmplitude (W b)
    A * Matrix.vecMulVec (ψ a) (star (ψ a)) * Aᴴ =
      Matrix.vecMulVec (ψ (a+y-z)) (star (ψ (a+y-z))) := by
  dsimp only
  rw [BellOutput.conjugation_vecMulVec, Matrix.mulVec_smul,
    Flagged.weyl_bell_displacement W phase hadd hadj]
  let t := phase y a * phase (y+a) (-z)
  have ht : t * star t = 1 := by
    change t * (starRingEnd ℂ) t = 1
    rw [Complex.mul_conj]
    simp [t, Complex.normSq_mul, hphase]
  ext i j : 1
  change (c * (t * _)) * star (c * (t * _)) = (c * _) * star (c * _)
  simp only [star_mul]
  linear_combination (c * Flagged.bellAmplitude (W (a+y-z)) i *
    star (Flagged.bellAmplitude (W (a+y-z)) j) * star c) * ht
