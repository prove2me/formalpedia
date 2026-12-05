-- Prove2me | solution 1 for Nonadditivity.SMFiniteTilt.diagonal_core_gain
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:27:37.499827+00:00
-- url     : https://prove2.me/submissions/1b1f224b-9a28-4db3-918e-5211553d5ba2

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_9f.hex_61.Thm_Nonadditivity_SMFiniteTilt_collision_marginals
import Theorems.hex_02.hex_f5.Thm_Nonadditivity_SMFiniteTilt_log_gain_of_boundary
import Theorems.hex_38.hex_48.Thm_Nonadditivity_SMFiniteTilt_log_weight_mean
import Theorems.hex_dc.hex_6f.Thm_Nonadditivity_SMFiniteTilt_orbit_polynomial_derivative
import Theorems.hex_27.hex_43.Thm_Nonadditivity_SMFiniteTilt_orbit_polynomial_value
import Theorems.hex_be.hex_76.Thm_Nonadditivity_SMFiniteTilt_orbit_polynomial_zero
import Theorems.hex_cf.hex_5e.Thm_Nonadditivity_SMFiniteTilt_spectral_mass
import Theorems.hex_1d.hex_b0.Thm_Nonadditivity_SMFiniteTilt_trace_boundary

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/









/-!
# Entropy and purity components of `nonadditivity.tex`

The results in the first sections are unconditional statements about finite
probability distributions and complex positive semidefinite matrices. Entropies
use natural logarithms. Divide by `Real.log 2` to obtain the paper's convention.

The Bell weight computation proves the Shannon entropy of the actual list of
weights. It does not claim to prove the quantum mixture entropy inequality,
the complementary-output entropy identity, or the Weyl extension theorem.
-/

namespace Nonadditivity.Entropy

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

noncomputable section















/-! ## Actual finite quantum density matrices -/





















































/-! ## Bell-mixture weights (the classical component of Lemma `bell`) -/









/-! ## The actual Bell-vector unitary identity -/







end

end Nonadditivity.Entropy

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/





/-!
# Concrete finite-dimensional channels

Channels are finite rectangular Kraus families satisfying the actual matrix
completeness equation. Positivity, trace preservation, ancilla positivity,
composition, tensor products and conjugate channels are proved from that data.
No abstract channel-property hypotheses are used to establish these facts.
-/

noncomputable section

namespace Nonadditivity.Channels

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix
open Nonadditivity.Entropy

variable {ι ο κ μ ν η : Type*}



namespace KrausChannel

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [Fintype κ]












































































end KrausChannel

section Operations

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
variable [Fintype κ] [Fintype μ] [DecidableEq μ] [Fintype ν] [Fintype η]

namespace KrausChannel

















end KrausChannel
end Operations

end Nonadditivity.Channels

end

/-! # The common classical law for conditional collision scores

For positive `X`, the pointwise weights are Hilbert–Schmidt overlaps with
unitary translates of `X`. The same weights work for every coordinate
subgroup, including subgroups related by successive mask enlargements. -/

noncomputable section
namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]







/-- Scalar phases cancel in conjugation by a projective representation. -/
theorem translate_add {G : Type*} [Add G] (U : G → unitary (Matrix d d ℂ))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (y z : G) (X : Matrix d d ℂ) : translate U y (translate U z X) = translate U (y+z) X := by
  obtain ⟨c,hc,hm⟩ := hmul y z
  have eq : translate U y (translate U z X) =
      ((U y : Matrix d d ℂ)*(U z : Matrix d d ℂ)) * X *
      ((U y : Matrix d d ℂ)*(U z : Matrix d d ℂ))ᴴ := by
    simp only [translate, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [eq,hm]
  simp [translate, Matrix.conjTranspose_smul, smul_smul, mul_comm ((starRingEnd ℂ) c) c, Complex.mul_conj, hc]



variable {p m : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p









end Nonadditivity.Collision

namespace Nonadditivity.Collision



variable {m : ℕ} {Y : Type*} [Fintype Y]





end Nonadditivity.Collision

namespace Nonadditivity.Collision
open scoped Matrix ComplexOrder

section MatrixSprinkling
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
open Channels




end MatrixSprinkling

end Nonadditivity.Collision

namespace Nonadditivity.Collision
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator



















end Nonadditivity.Collision

namespace Nonadditivity.Collision



variable {d : Type*} [Fintype d]









end Nonadditivity.Collision

namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder
variable {d G : Type*} [Fintype d] [DecidableEq d] [Fintype G] [AddCommGroup G]







variable {p m : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p






end Nonadditivity.Collision

namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator





variable {d : Type*} [Fintype d] [DecidableEq d]


















end Nonadditivity.Collision

namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator













end Nonadditivity.Collision

end

/-! Spectral moments of the full displacement average. -/

noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Finset Matrix Channels
open scoped Matrix MatrixOrder ComplexOrder
variable {d G : Type*} [Fintype d] [DecidableEq d] [Fintype G] [AddCommGroup G]
local notation "Mat" => Matrix d d ℂ



/-- The averaged orbit is exactly the reference eigenvalue matrix. -/
theorem average_entry (U : G → unitary Mat) (X : Mat) (b : d → ℝ)
    (href : (KrausChannel.uniformUnitary U).map X = Matrix.diagonal (fun i => (b i : ℂ)))
    (i j : d) :
    (Fintype.card G : ℂ)⁻¹ * ∑ y, Collision.translate U y X i j =
      Matrix.diagonal (fun i => (b i : ℂ)) i j := by
  have eq := congrArg (fun A : Mat => A i j) href
  simpa [KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,
    Collision.translate,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum] using eq

end Nonadditivity.SMFiniteTilt

end

/-! Endpoint norms of the analytic family for the fixed-mask collision gain. -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Collision Channels Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder







variable {d : Type*} [Fintype d] [DecidableEq d]



/-- The Bernoulli sum of masked purities is positive for a normalized
input, without a full-rank hypothesis. -/
theorem phase_budget_pos {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (b : d → ℝ) (mass : ∑ i,b i=1)
    (href : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i:ℂ)))
    (K η : ℝ) (hK : 0<K) (hη : 0<η) (hη' : η<1) :
    0 < ∑ t, Tilt.maskMass η t * (K⁻¹^(trueSites t).card * maskScore U ρ (trueSites t)) := by
  have unit : ρ.trace=1 := by
    rw [← (KrausChannel.uniformUnitary U).trace_map ρ,href,Matrix.trace_diagonal,←Complex.ofReal_sum,mass,Complex.ofReal_one]
  let a : DensityMatrix d := ⟨ρ,hρ,unit⟩
  apply sum_pos _ univ_nonempty
  intro t _
  refine mul_pos (prod_pos fun i _ => by cases t i <;> simp [hη, sub_pos.mpr hη']) (mul_pos (pow_pos (inv_pos.mpr hK) _) ?_)
  let σ := (MaskAction.conditionalChannel (fun i => decide (i ∈ trueSites t)) U).output a
  change 0 < (σ.matrix*σ.matrix).trace.re
  rw [σ.trace_square_eq_purity,Complex.ofReal_re]
  exact σ.purity_pos



end Nonadditivity.SMFiniteTilt

end

/-! Sharp fixed-mask collision gain from the displacement correlations themselves. -/


open Nonadditivity
open Nonadditivity.SMFiniteTilt
open Collision Finset Channels
open scoped Matrix MatrixOrder ComplexOrder

theorem solution {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ)*(U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (b : d → ℝ) (hb : ∀ i, 0 ≤ b i)
    (mass : ∑ i, b i = 1)
    (href : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i : ℂ)))
    (D K η : ℝ) (hD : 0 < D) (hK : 0 < K) (hη : 0 < η) (hη' : η < 1) :
    (Real.log D + ∑ i, b i*Real.log (b i))/Real.log 2 +
      ∑ j, gain p η K⁻¹ (relativeSquare b ((MaskAction.conditionalChannel
        (fun i => decide (i ∈ ({j} : Finset (Fin m)))) U).map ρ)) ≤
      Real.logb 2 (∑ t, Tilt.maskMass η t *
        (K⁻¹^(trueSites t).card * (D * maskScore U ρ (trueSites t)))) := by
  classical
  let q := (Fintype.card (Fin m → ZMod p) : ℝ)⁻¹
  let R (y : Fin m → ZMod p) := translate U y ρ
  let w := phaseWeight (m:=m) p η K
  let Z := Matrix.diagonal (fun i => (((Real.sqrt (b i))⁻¹ : ℝ) : ℂ))
  let μ (y : Fin m → ZMod p) := q*(ρ*Z*R y*Z).trace.re
  let G (j : Fin m) := relativeSquare b ((MaskAction.conditionalChannel
    (fun i => decide (i ∈ ({j} : Finset (Fin m)))) U).map ρ)
  let A := ∑ t, Tilt.maskMass η t * (K⁻¹^(trueSites t).card * maskScore U ρ (trueSites t))
  have avg (i j : d) : (q:ℂ) * ∑ y, R y i j = Matrix.diagonal (fun i => (b i:ℂ)) i j := by
    simpa only [q,R,Complex.ofReal_inv,Complex.ofReal_natCast] using average_entry U ρ b href i j
  have geom := spectral_mass U (Collision.translate_add U hmul) ρ b href
  have normal := orbit_polynomial_zero ρ R q b hb mass avg geom
  have der := orbit_polynomial_derivative ρ R q b hb w avg geom
  change (∑ a, orbitCoeff ρ R q b a * (orbitExponent w b a : ℂ)).re =
    (∑ y, μ y * Real.log (w y)) + ∑ i, b i*Real.log (b i) at der
  have marg := collision_marginals U hmul ρ b hb mass href
  change (∑ y, μ y) = 1 ∧ ∀ j, (∑ y, if y j = 0 then μ y else 0) = G j/p at marg
  have mean := log_weight_mean μ G hK hη.le hη' marg.1 marg.2
  change (∑ y, μ y * Real.log (w y)) = Real.log 2 * ∑ j, gain p η K⁻¹ (G j) at mean
  have edges := trace_boundary U hmul ρ hρ b hb mass href K η hK hη hη'
  have hA : 0 < A := phase_budget_pos U ρ hρ b mass href K η hK hη hη'
  have bounded := log_gain_of_boundary (orbitCoeff ρ R q b) (orbitExponent w b) normal hA
    (fun z hz => by rw [orbit_polynomial_value]; exact edges.1 z hz)
    (fun z hz => by rw [orbit_polynomial_value]; exact edges.2 z hz)
  rw [der,mean] at bounded
  have factor : (∑ t, Tilt.maskMass η t * (K⁻¹^(trueSites t).card *
      (D * maskScore U ρ (trueSites t)))) = D*A := by
    dsimp only [A]
    rw [Finset.mul_sum]
    exact sum_congr rfl fun t _ => by ring
  rw [factor,Real.logb,Real.log_mul hD.ne' hA.ne']
  change (Real.log D + ∑ i, b i*Real.log (b i))/Real.log 2 +
    ∑ j, gain p η K⁻¹ (G j) ≤ _
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (mul_le_mul_iff_of_pos_right log2).mp
  rw [add_mul,div_mul_cancel₀ _ log2.ne',div_mul_cancel₀ _ log2.ne']
  linarith only [bounded,mul_comm (∑ j, gain p η K⁻¹ (G j)) (Real.log 2)]
