-- Prove2me | solution 1 for Nonadditivity.SMFiniteTilt.wide_original_effects
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:56:57.305622+00:00
-- url     : https://prove2.me/submissions/434352f9-7e78-4992-980b-c0ecaa9ace9e

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Fin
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
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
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
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_cb.hex_86.Thm_Nonadditivity_SMFiniteBin_omitted_probability
import Theorems.hex_e2.hex_d3.Thm_Nonadditivity_SMFiniteTilt_fixed_mask_gain
import Theorems.hex_b5.hex_43.Thm_Nonadditivity_SMFiniteTilt_omitted_average
import Theorems.hex_f6.hex_9a.Thm_Nonadditivity_SMFiniteTilt_omitted_slope
import Theorems.hex_62.hex_36.Thm_Nonadditivity_SMFiniteTilt_original_mask_tilt_of_fixed_gain
import Theorems.hex_67.hex_45.Thm_Nonadditivity_SMFiniteTilt_stationary_ratio_near
import Theorems.hex_a6.hex_e7.Thm_Nonadditivity_SMFiniteTilt_wide_effects_of_means
import Theorems.hex_9b.hex_7c.Thm_Nonadditivity_SMPhysicalSecants_wide_mask_secants

namespace Nonadditivity.SMFiniteContact
end Nonadditivity.SMFiniteContact

/-! A change of Bernoulli measure keeps the Weyl-coefficient estimate at the
single density used to define admissibility, even when the mask is enlarged. -/

noncomputable section
namespace Nonadditivity.NonadditiveSingleWeight

open Channels Collision Filter
open scoped Matrix MatrixOrder ComplexOrder Topology



theorem reciprocalTilt_pos {u v : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) : 0 < reciprocalTilt u v :=
  div_pos (mul_pos hv (sub_pos.mpr hu1)) (mul_pos hu (sub_pos.mpr hv1))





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

/-! Finite contact estimates for Lemmas S7 and S9. -/
namespace Nonadditivity.SMContactRates

/-- With the manuscript's interval size, the retention probability is at least one half. -/
theorem retention_half {p : ℕ} (hp : 1 < p) :
    let k : ℝ := Nat.sqrt p
    1/2 ≤ (p-k)/(p+k^2-2*k) := by
  intro k
  have primeSize : (1:ℝ) < p := by exact_mod_cast hp
  have square : k^2 ≤ p := by dsimp only [k]; exact_mod_cast Nat.sqrt_le' p
  have denominator : 0 < (p:ℝ)+k^2-2*k := by nlinarith only [primeSize, sq_nonneg (k-1)]
  apply (le_div_iff₀ denominator).mpr
  linarith only [square]











end Nonadditivity.SMContactRates

/-! The finite collision gain on the actual mask channel, in bits.
Diagonalizing the reference state and restricting the twirl to the omitted
coordinates transports the diagonal estimate to an arbitrary mask. -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt

open Affinity Collision Channels Entropy NonadditiveSingleWeight Finset
open scoped Matrix MatrixOrder ComplexOrder





/-- The finite original-mask tilt (S16). A single radial Weyl moment
of the input controls its actual neighboring conditional states. -/
theorem original_mask_tilt {p m : ℕ} [NeZero p] {d : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d] (S : PhysicalSprinkling.System p m d)
    (ρ : DensityMatrix d) (hm : 0 < m) (r : (Fin m → Bool) → ℕ)
    (e : ∀ T, Fin (r T) ≃ {i : Fin m // i ∉ trueSites T})
    {k u l η slack : ℝ} (hk : 0 < k) (hu : 0 < u) (hu1 : u < 1)
    (hl : 0 < l) (hl1 : l < 1) (hη : 0 < η) (hη' : η ≤ 1/2)
    (rate : (p:ℝ)/k = 1 + ((p:ℝ)-1)*u)
    (contact : l = u*((p:ℝ)/k)/(1+((p:ℝ)-1)*u^2))
    (radial : ∑ v, u^(univ.filter (fun i => v i ≠ 0)).card * Complex.normSq (ρ.matrix*S.W v).trace ≤
      Real.exp ((m:ℝ)*(Real.log 2 * slack + Real.log (1+((p:ℝ)-1)*u^2)/2))) :
    let f := fun T => (Real.log (Fintype.card d)-(coreState S.U ρ (trueSites T)).vonNeumann)/Real.log 2
    let deficit := l*Real.logb 2 ((p:ℝ)/k) - Real.logb 2 (1+((p:ℝ)-1)*u^2)/2 + slack -
      (∑ T, Tilt.maskMass l T * f T)/m
    let G := fun T (j : Fin (r T)) => collision
      (coreState S.U ρ (insert ((e T) j).val (trueSites T))) (coreState S.U ρ (trueSites T))
    ((∑ T, Tilt.maskMass l T * ∑ j, k*G T j/p) / m)/(1-l) ≤
      k*(-Real.log (1-η)+Real.log 2*deficit/(1-l)) / Real.log (1+k*η/(1+((1-l)/l)*η)) := by
  apply original_mask_tilt_of_fixed_gain S ρ hm r e hk hu hu1 hl hl1 hη hη' rate contact radial
  intro T
  have hη1 : η < 1 := by linarith only [hη']
  have hμpos := add_pos_of_pos_of_nonneg hl (mul_nonneg (sub_nonneg.mpr hl1.le) hη.le)
  have hμ1 : l+(1-l)*η < 1 := by
    nlinarith only [mul_pos (sub_pos.mpr hl1) (sub_pos.mpr hη1)]
  exact fixed_mask_gain S.U S.mul ρ T (e T) _ η (reciprocalTilt_pos hu hu1 hμpos hμ1) hη hη1

end Nonadditivity.SMFiniteTilt

end

/-! The finite original mask tests at the revised prime cutoff. -/

open Nonadditivity
open Nonadditivity.SMFiniteTilt
open Affinity Collision Entropy Finset MaskDerivative PhysicalSprinkling SMFiniteBin
open scoped Matrix ComplexOrder MatrixOrder

theorem solution {p m : ℕ} [Fact p.Prime] {d : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d]
    (P : System p m d) (ρ : DensityMatrix d) (Q : QualitativeParameters.Bounds p)
    (hm : 0 < m) {ε : ℝ} (big : 336 ≤ Real.log (p:ℝ))
    (radial : ∑ v, Q.u^(univ.filter (fun i => v i ≠ 0)).card * Complex.normSq (ρ.matrix*P.W v).trace ≤
      (2:ℝ)^((m:ℝ)*(Real.logb 2 (1+Q.k*Q.u^2)/2+ε))) :
    let K := (p:ℝ)/Q.root
    let h := fun v => mean (deficit P ρ) v / ((m:ℝ)*Real.log 2)
    let δ := Q.l*Real.logb 2 K - Real.logb 2 (1+Q.k*Q.u^2)/2+ε - h Q.l
    let ω := 4/(10^6*Real.log (p:ℝ))
    δ ≤ DeterministicCatalogue.sharpShortfall p →
    ∃ L : ((Fin m → Bool) × Fin m) → Mat d,
      (∀ j, 0 ≤ L j ∧ L j ≤ (2:ℝ)^(-ω) • (1 : Mat d) ∧
        (MaskAction.conditionalChannel j.1 P.U).map (L j) ≤ K⁻¹ • (1 : Mat d) ∧
        (MaskAction.conditionalChannel (Function.update j.1 j.2 true) P.U).map (L j) = L j) ∧
      (∑ j, omittedWeight Q.l j*(1-((state P ρ (Function.update j.1 j.2 true)).matrix*L j).trace.re)) ≤ 3*ω := by
  intro K h δ ω sat
  let u := (10^6:ℝ)*Real.log (p:ℝ)
  let x := (u^4)⁻¹
  have u10 : 10 ≤ u := by dsimp only [u]; linarith only [big]
  have up : 0 < u := by linarith
  have hx : 0 < x := inv_pos.mpr (pow_pos up 4)
  have hx' : x ≤ 0.09 := by
    have hpow := pow_le_pow_left₀ (by norm_num : 0 ≤ (10:ℝ)) u10 4
    exact (inv_le_iff_one_le_mul₀ (pow_pos up 4)).mpr (by linarith only [hpow])
  have hω : 0 < ω := div_pos (by norm_num) up
  have hω' : ω ≤ 1 := (div_le_iff₀ up).mpr (by linarith)
  have width : 125*x ≤ ω^4 := by
    change 125*(u^4)⁻¹ ≤ (4/u)^4
    rw [div_pow,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by norm_num) (pow_nonneg up.le _)
  have margin : δ ≤ x^2/Real.sqrt p := by
    apply sat.trans_eq
    dsimp only [DeterministicCatalogue.sharpShortfall,x,u]
    rw [mul_inv,inv_pow,div_eq_mul_inv]
    ring
  classical
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have root1 := Real.one_le_sqrt.mpr hp1
  have rp : 0 < Real.sqrt p := by linarith
  have floorroot : Q.root ≤ Real.sqrt p := by
    rw [Q.root_eq]
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (by simpa only [sq] using Nat.sqrt_le p : (Nat.sqrt p)^2 ≤ p)
  have kpos : 0<K := div_pos (by linarith) Q.root_pos
  let η := x/Real.sqrt p
  have ηp : 0<η := div_pos hx rp
  have ηx : η ≤ x := div_le_self hx.le root1
  have kη : Q.root*η ≤ x := by
    change Q.root*(x/Real.sqrt p) ≤ x
    rw [←mul_div_assoc,div_le_iff₀ rp]
    nlinarith only [mul_le_mul_of_nonneg_right floorroot hx.le]
  have hη' : η≤1/2 := by linarith
  have half : 1/2 ≤ Q.l := by
    rw [Q.l_eq,Q.root_eq]
    exact SMContactRates.retention_half (Fact.out : p.Prime).one_lt
  have hl : 0 < Q.l := by linarith
  have hl' : Q.l < 1 := by linarith [Q.retention_hi]
  have mass := omitted_probability hm hl.le hl'
  apply wide_effects_of_means P ρ Prod.fst Prod.snd _ mass.1 mass.2 kpos hx.le hω hω' width
  · let r (T : Fin m → Bool) := Fintype.card {i : Fin m // i ∉ trueSites T}
    let e (T : Fin m → Bool) : Fin (r T) ≃ {i : Fin m // i ∉ trueSites T} := (Fintype.equivFin _).symm
    have contact : Q.l = Q.u*((p:ℝ)/Q.root)/(1+((p:ℝ)-1)*Q.u^2) := by
      rw [←Q.ratio,←Q.k_eq,Q.contact]
    have rad : ∑ v, Q.u^(univ.filter (fun i => v i ≠ 0)).card*Complex.normSq (ρ.matrix*P.W v).trace ≤
        Real.exp ((m:ℝ)*(Real.log 2*ε+Real.log (1+((p:ℝ)-1)*Q.u^2)/2)) := by
      rw [←Q.k_eq]
      apply radial.trans
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
      apply (Real.exp_le_exp.mpr _)
      dsimp only [Real.logb]
      have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [h2]
      ring_nf
      exact le_rfl
    have H := original_mask_tilt P ρ hm r e Q.root_pos Q.u_pos Q.u_lt_one hl hl' ηp hη'
      (by rw [←Q.k_eq,←Q.ratio]) contact rad
    have truth (T : Fin m → Bool) : PhysicalSprinkling.bits (trueSites T) = T := by
      funext i; cases h : T i <;> simp [PhysicalSprinkling.bits,trueSites,h]
    have base (T : Fin m → Bool) : coreState P.U ρ (trueSites T) = state P ρ T := by
      change (MaskAction.conditionalChannel (PhysicalSprinkling.bits (trueSites T)) P.U).output ρ = _
      rw [truth]; rfl
    have localState (T : Fin m → Bool) (i : Fin m) :
        coreState P.U ρ (insert i (trueSites T)) = state P ρ (Function.update T i true) := by
      change (MaskAction.conditionalChannel (PhysicalSprinkling.bits (insert i (trueSites T))) P.U).output ρ = _
      have ins : PhysicalSprinkling.bits (insert i (trueSites T)) = Function.update T i true := by
        funext j
        by_cases eq : j=i
        · subst j; simp [PhysicalSprinkling.bits]
        · simp [PhysicalSprinkling.bits,trueSites,eq,Function.update_of_ne]
      rw [ins]; rfl
    let g (j : (Fin m → Bool) × Fin m) := collision (state P ρ (Function.update j.1 j.2 true)) (state P ρ j.1)/K
    change ∑ j, omittedWeight Q.l j*g j ≤ _
    have norm : ∑ j, omittedWeight Q.l j*g j =
        ((∑ T, Tilt.maskMass Q.l T * ∑ i, Q.root*collision
        (coreState P.U ρ (insert ((e T) i).val (trueSites T)))
        (coreState P.U ρ (trueSites T))/p)/(m:ℝ))/(1-Q.l) := by
      rw [omitted_average Q.l r e]
      simp only [g,localState,base,K,div_div_eq_mul_div]
      congr 2
      exact sum_congr rfl fun T _ => congrArg (Tilt.maskMass Q.l T * ·)
        (sum_congr rfl fun i _ => by ring)
    have deficit_eq :
        Q.l*Real.logb 2 ((p:ℝ)/Q.root) - Real.logb 2 (1+((p:ℝ)-1)*Q.u^2)/2+ε -
        (∑ T,Tilt.maskMass Q.l T*((Real.log (Fintype.card d)-
          (coreState P.U ρ (trueSites T)).vonNeumann)/Real.log 2))/m = δ := by
      simp only [base,δ,h,deficit,K,Q.k_eq,mean,Tilt.maskMass,MaskDerivative.bit,
        mul_div_assoc',←Finset.sum_div]
      ring
    dsimp only at H
    rw [deficit_eq] at H
    rw [norm]
    apply H.trans
    apply stationary_ratio_near Q.root_pos half Q.retention_hi hx (by linarith) ηp ηx kη
    simpa only [η,sq,div_mul_eq_mul_div] using margin
  · have big' : 336 ≤ Q.L := by rwa [Q.L_eq]
    have sec := SMPhysicalSecants.wide_mask_secants P ρ Q hm (θ:=0.01) big'
      (by norm_num) (by linarith only [Q.retention_hi]) radial sat
    have id := omitted_slope P ρ hm hl'
    change (∑ j, omittedWeight Q.l j*(relativeEntropy (state P ρ (Function.update j.1 j.2 true))
      (state P ρ j.1)/Real.log 2)) = deriv h Q.l at id
    apply LE.le.trans_eq _ id.symm
    simpa only [Q.L_eq] using sec.1
