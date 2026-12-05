-- Prove2me | Definitions.hex_1b.hex_12.Def_CapacityGap_RandomMoment
-- name    : CapacityGap_RandomMoment
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:55:07.457691+00:00
-- url     : https://prove2.me/theorems/1b12c469-af37-5a77-8ce3-58ece9f75aca
-- title:
--   Moments of the finite twisted regular representation
-- statement:
--   The matrix of a shift by `v` carries phase `e_p(J(v,b))` on basis vector `b`.
--   Its multiplication law gives the ordered phase used in the averaged word count.
--
--   Twisted left regular shift on the Hilbert space indexed by the displacement group. The Hermitian Weyl polynomial written in the finite regular representation.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/RandomMoment.lean

import Definitions.hex_11.hex_bf.Def_CapacityGap_Moment
import Definitions.hex_48.hex_ff.Def_CapacityGap_RandomForm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_16.hex_1e.Def_Nonadditivity_HaarModel

namespace Nonadditivity.HaarMomentTail
end Nonadditivity.HaarMomentTail

/-! # Moments of the finite twisted regular representation

The matrix of a shift by `v` carries phase `e_p(J(v,b))` on basis vector `b`.
Its multiplication law gives the ordered phase used in the averaged word count.
-/

noncomputable section
namespace Nonadditivity.RandomMoment
open RandomForm
open scoped BigOperators
variable {p m : ℕ}

 abbrev V (p m : ℕ) := Fin m → ZMod p
 abbrev Form (p m : ℕ) := UpperPairs (Fin m) → ZMod p







variable [NeZero p]

/-- Twisted left regular shift on the Hilbert space indexed by the displacement group. -/
def shift (J : Nonadditivity.RandomMoment.Form p m) (v : Nonadditivity.RandomMoment.V p m) : Matrix (Nonadditivity.RandomMoment.V p m) (Nonadditivity.RandomMoment.V p m) ℂ :=
  Matrix.of fun a b => if a = v + b then ZMod.stdAddChar (alternating J v b) else 0







/-- The Hermitian Weyl polynomial written in the finite regular representation. -/
def radialOperator (J : Nonadditivity.RandomMoment.Form p m) (z : ℝ) : Matrix (Nonadditivity.RandomMoment.V p m) (Nonadditivity.RandomMoment.V p m) ℂ :=
  ∑ v, ((z : ℂ) ^ (Finset.univ.filter (fun i => v i ≠ 0)).card) • shift J v

 def wordPhase {n : ℕ} (J : Nonadditivity.RandomMoment.Form p m) (W : Fin n → Nonadditivity.RandomMoment.V p m) : ZMod p :=
  ∑ s, ∑ t, if s < t then alternating J (W s) (W t) else 0



 def wt {I : Type*} [Fintype I] {K : Type*} [Zero K] [DecidableEq K] (x : I → K) : ℕ :=
  (Finset.univ.filter (fun i => x i ≠ 0)).card

section Representation
variable {d : Type*} [Fintype d] [DecidableEq d]

 def wordTerm {n : ℕ} (J : Nonadditivity.RandomMoment.Form p m) (U : Nonadditivity.RandomMoment.V p m → Matrix d d ℂ) (z : ℂ) (W : Fin n → Nonadditivity.RandomMoment.V p m) : Matrix d d ℂ :=
  ((∏ t, z ^ Nonadditivity.RandomMoment.wt (W t)) * ZMod.stdAddChar (Nonadditivity.RandomMoment.wordPhase J W)) • U (∑ t, W t)







end Representation



 def wordWeight {n : ℕ} (z : ℝ) (W : Fin n → Nonadditivity.RandomMoment.V p m) : ℝ := ∏ t, z ^ Nonadditivity.RandomMoment.wt (W t)





 def pairing {n : ℕ} (x y : Fin n → ZMod p) : ZMod p :=
  ∑ s, ∑ t, if s < t then x s * y t - x t * y s else 0









open scoped Matrix.Norms.L2Operator





section Physical
variable {p m : ℕ} [Fact p.Prime]
open scoped Matrix Kronecker Matrix.Norms.L2Operator
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]









end Physical

end Nonadditivity.RandomMoment


