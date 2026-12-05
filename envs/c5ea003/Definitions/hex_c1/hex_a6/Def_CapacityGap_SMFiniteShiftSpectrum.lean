-- Prove2me | Definitions.hex_c1.hex_a6.Def_CapacityGap_SMFiniteShiftSpectrum
-- name    : CapacityGap_SMFiniteShiftSpectrum
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:11:36.457428+00:00
-- url     : https://prove2.me/theorems/c1a6083a-8dcd-5354-82c2-4e97dbe0513f
-- title:
--   Spectral multipliers and boundary phases for the tilted query test
-- statement:
--   Spectral multipliers and boundary phases for the tilted query test.
--
--   The complex spectral multiplier in a given orthonormal eigenbasis. Eigenprojectors, multiplied by the zeroth-order weights of the flow. Unitary formed from the imaginary part of a spectral exponential.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteShiftSpectrum.lean

import Mathlib.Analysis.Convex.Slope
import Definitions.hex_a2.hex_1d.Def_CapacityGap_SMFiniteShiftStrip
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fintype.Basic

/-! Spectral multipliers and boundary phases for the tilted query test. -/
noncomputable section
namespace Nonadditivity.SMFiniteShift
open Affinity Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The complex spectral multiplier in a given orthonormal eigenbasis. -/
def spec (U : unitary (Mat d)) (f : d → ℂ) : Mat d :=
  Unitary.conjStarAlgAut ℂ (Mat d) U (Matrix.diagonal f)

theorem spec_mul (U : unitary (Mat d)) (f g : d → ℂ) :
    spec U f * spec U g = spec U (fun i => f i*g i) := by
  simp only [spec, ←map_mul, Matrix.diagonal_mul_diagonal]

theorem spec_one (U : unitary (Mat d)) : spec U (fun _ => 1) = 1 := by
  rw [spec,Matrix.diagonal_one,map_one]



theorem spec_adj (U : unitary (Mat d)) (f : d → ℂ) :
    (spec U f)ᴴ = spec U (fun i => star (f i)) := by
  change star ((Unitary.conjStarAlgAut ℂ (Mat d) U) _) = _
  rw [←map_star]
  simp only [spec,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]
  rfl

/-- Eigenprojectors, multiplied by the zeroth-order weights of the flow. -/
def terms (U : unitary (Mat d)) (b : d → ℂ) (i : d) : Mat d :=
  b i • spec U (fun j => if j=i then 1 else 0)







/-- Unitary formed from the imaginary part of a spectral exponential. -/
def phase (U : unitary (Mat d)) (s : d → ℝ) (z : ℂ) : unitary (Mat d) := by
  let v (i : d) := Complex.exp ((z.im*(s i):ℝ)*Complex.I)
  refine ⟨spec U v, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  change spec U v*(spec U v)ᴴ=1
  rw [spec_adj,spec_mul,←spec_one U]
  congr 1
  funext i
  rw [show v i*star (v i)=(Complex.normSq (v i):ℂ) from Complex.mul_conj _,
    Complex.normSq_eq_norm_sq]
  simp [v,Complex.norm_exp]







end Nonadditivity.SMFiniteShift


