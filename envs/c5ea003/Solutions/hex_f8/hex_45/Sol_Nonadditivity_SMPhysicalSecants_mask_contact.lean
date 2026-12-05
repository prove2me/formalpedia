-- Prove2me | solution 1 for Nonadditivity.SMPhysicalSecants.mask_contact
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:29:39.853903+00:00
-- url     : https://prove2.me/submissions/6628db96-55fa-4501-8433-5a59d1d2dd48

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_c1.hex_4a.Def_CapacityGap_PhysicalSprinkling
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_f0.hex_8d.Def_CapacityGap_NonadditiveSingleWeight
import Definitions.hex_28.hex_b5.Def_CapacityGap_QualitativeParameters
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_b1.hex_be.Thm_Nonadditivity_MaskAction_conditional_coefficient
import Theorems.hex_da.hex_0e.Thm_Nonadditivity_MaskedPurity_entropyFromMaskedCoefficients

/-! A change of Bernoulli measure keeps the Weyl-coefficient estimate at the
single density used to define admissibility, even when the mask is enlarged. -/

noncomputable section
namespace Nonadditivity.NonadditiveSingleWeight

open Channels Collision Filter
open scoped Matrix MatrixOrder ComplexOrder Topology







theorem reciprocalTilt_contact (k u : ℝ) (hk : 0 ≤ k) (hu : 0 < u) (hu1 : u < 1) :
    reciprocalTilt u (u*(1+k*u)/(1+k*u^2)) = 1+k*u := by
  have hH : 0 < 1+k*u^2 := by positivity
  have hc : 1-u*(1+k*u)/(1+k*u^2) = (1-u)/(1+k*u^2) := by field_simp; ring
  rw [reciprocalTilt,hc]
  field_simp [hu.ne', (sub_pos.mpr hu1).ne',hH.ne']

section Purity
variable {m : ℕ} {d L : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype L] [Nonempty L] [DecidableEq L] (W : L → Matrix d d ℂ)
  (hcard : Fintype.card L = Fintype.card d ^ 2)
  (horth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0)
  (ρ : Entropy.DensityMatrix d) (σ : (Fin m → Bool) → Entropy.DensityMatrix d)
  (supp : L → Finset (Fin m))
  (hmask : ∀ t j, ((σ t).matrix * W j).trace =
    if ∀ i ∈ supp j, t i = true then (ρ.matrix * W j).trace else 0)

include hcard horth hmask




end Purity

/-- Exact loss of the Bernoulli tilt away from the contact density. -/
theorem tilt_kl {u v l : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) (hl : 0 < l) (hl1 : l < 1) :
    Real.log ((1-v)/(1-u)) + l*Real.log (reciprocalTilt u v) =
    Contact.binaryKL l u - Contact.binaryKL l v := by
  have hu' := sub_pos.mpr hu1
  have hv' := sub_pos.mpr hv1
  have hl' := sub_pos.mpr hl1
  simp only [reciprocalTilt,Contact.binaryKL,Real.log_div hv'.ne' hu'.ne',
    Real.log_div (mul_pos hv hu').ne' (mul_pos hu hv').ne',
    Real.log_mul hv.ne' hu'.ne',Real.log_mul hu.ne' hv'.ne',
    Real.log_div hl.ne' hu.ne',Real.log_div hl.ne' hv.ne',
    Real.log_div hl'.ne' hu'.ne',Real.log_div hl'.ne' hv'.ne']
  ring



section Purity
variable {m : ℕ} {d L : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype L] [Nonempty L] [DecidableEq L] (W : L → Matrix d d ℂ)
  (hcard : Fintype.card L = Fintype.card d ^ 2)
  (horth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0)
  (ρ : Entropy.DensityMatrix d) (σ : (Fin m → Bool) → Entropy.DensityMatrix d)
  (supp : L → Finset (Fin m))
  (hmask : ∀ t j, ((σ t).matrix * W j).trace =
    if ∀ i ∈ supp j, t i = true then (ρ.matrix * W j).trace else 0)

include hcard horth hmask




end Purity

end Nonadditivity.NonadditiveSingleWeight

end

/-! Enlarged-mask entropy comparisons for actual Kraus outputs of one fixed
input. The core can depend on the first mask. -/
noncomputable section
namespace Nonadditivity.PhysicalSprinkling
open Entropy Channels Finset MaskDerivative SprinkledMask Contact
open scoped Matrix
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool
local notation "V" => Fin m → ZMod p










variable (P : System p m d) (ρ : DensityMatrix d)





theorem radial_upper (k u v η : ℝ) (hv : 0<v) (hv' : v<1) (hu : 0<u) (hu' : u<1)
    (radial : (∑ w : V, u^(univ.filter (fun i => w i≠0)).card*Complex.normSq (ρ.matrix*P.W w).trace) ≤
      Real.exp ((m:ℝ)*(Real.log (1+k*u^2)/2+η))) :
    mean (deficit P ρ) v ≤ (m:ℝ)*(binaryKL v u+Real.log (1+k*u^2)/2+η) := by
  let sup (w : V) := univ.filter fun i => w i≠0
  have mask (b : Mask) (w : V) : ((state P ρ b).matrix*P.W w).trace =
      if ∀ i ∈ sup w, b i=true then (ρ.matrix*P.W w).trace else 0 := by
    simpa [state,sup] using MaskAction.conditional_coefficient P.U P.W P.conj b ρ.matrix w
  have h := MaskedPurity.entropyFromMaskedCoefficients P.W P.card P.orth ρ (state P ρ) sup mask hv hv' hu hu' radial
  change mean (deficit P ρ) v ≤ (m:ℝ)*binaryKL v u + (m:ℝ)*(Real.log (1+k*u^2)/2+η) at h
  linarith only [h]





end Nonadditivity.PhysicalSprinkling

end

/-! The finite secants of the actual mask-channel profile, from a single Weyl moment. -/
noncomputable section
namespace Nonadditivity.SMPhysicalSecants

open Entropy Contact NonadditiveSingleWeight MaskDerivative PhysicalSprinkling Finset

variable {p N : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

omit [Fact p.Prime] in
/-- Evaluating the Bernoulli tilt at the physical retention probability gives
the exact affine term in the contact bound. -/
private theorem contact_identity (Q : QualitativeParameters.Bounds p) {v : ℝ}
    (hv : 0 < v) (hv' : v < 1) :
    binaryKL v Q.u + Real.log (1+Q.k*Q.u^2)/2 =
      v*Q.theta - Real.log (1+Q.k*Q.u^2)/2 + binaryKL v Q.l := by
  have hl : 0 < Q.l := by linarith [Q.retention_lo]
  have hl' : Q.l < 1 := by linarith [Q.retention_hi]
  have hcost : 0 < 1+Q.k*Q.u^2 := by nlinarith [mul_nonneg Q.kpos.le (sq_nonneg Q.u)]
  have ratio : (1-Q.l)/(1-Q.u) = 1/(1+Q.k*Q.u^2) := by
    rw [div_eq_div_iff (sub_pos.mpr Q.u_lt_one).ne' hcost.ne', sub_mul, Q.contact,
      div_mul_cancel₀ _ hcost.ne']
    ring
  have tilt := tilt_kl Q.u_pos Q.u_lt_one hl hl' hv hv'
  rw [ratio, one_div, Real.log_inv,
    show reciprocalTilt Q.u Q.l = 1+Q.k*Q.u by
      rw [Q.contact, reciprocalTilt_contact Q.k Q.u Q.kpos.le Q.u_pos Q.u_lt_one],
    Q.ratio, ← Q.theta_eq] at tilt
  linarith only [tilt]





end Nonadditivity.SMPhysicalSecants

end

/-! The finite secants of the actual mask-channel profile, from a single Weyl moment. -/

open Nonadditivity
open Nonadditivity.SMPhysicalSecants

open Entropy Contact NonadditiveSingleWeight MaskDerivative PhysicalSprinkling Finset

variable {p N : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

theorem solution (P : System p N d) (ρ : DensityMatrix d) (Q : QualitativeParameters.Bounds p)
    (hN : 0 < N) {ε v : ℝ} (hv : 0 < v) (hv' : v < 1)
    (radial : (∑ w : Fin N → ZMod p, Q.u^(univ.filter (fun i => w i ≠ 0)).card *
      Complex.normSq (ρ.matrix*P.W w).trace) ≤
      (2:ℝ)^((N:ℝ)*(Real.logb 2 (1+Q.k*Q.u^2)/2+ε))) :
    let rate := Real.logb 2 ((p:ℝ)/Q.root)
    let ceiling := Q.l*rate - Real.logb 2 (1+Q.k*Q.u^2)/2 + ε
    mean (deficit P ρ) v / ((N:ℝ)*Real.log 2) ≤
      ceiling+(v-Q.l)*rate + binaryKL v Q.l / Real.log 2 := by
  intro rate ceiling
  have ln2 := Real.log_pos one_lt_two
  have size : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have expChange :
      (2:ℝ)^((N:ℝ)*(Real.logb 2 (1+Q.k*Q.u^2)/2+ε)) =
        Real.exp ((N:ℝ)*(Real.log (1+Q.k*Q.u^2)/2+ε*Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.logb]
    congr 1
    field_simp
  have bound := radial_upper P ρ Q.k Q.u v (ε*Real.log 2) hv hv' Q.u_pos Q.u_lt_one
    (radial.trans_eq expChange)
  rw [contact_identity Q hv hv'] at bound
  rw [div_le_iff₀ (mul_pos size ln2)]
  dsimp only [ceiling, rate, Real.logb]
  rw [← Q.theta_eq]
  convert bound using 1
  field_simp
  ring
