-- Prove2me | solution 1 for Nonadditivity.NonadditiveSingleWeight.stationary_purity
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:22:56.19187+00:00
-- url     : https://prove2.me/submissions/8eed8e70-9178-4aa0-9baf-e8a76dad6ebe

import Mathlib.Analysis.Convex.Slope
import Theorems.hex_ce.hex_e8.Thm_Nonadditivity_Contact_bellContact
import Theorems.hex_1e.hex_d6.Thm_Nonadditivity_NonadditiveSingleWeight_log_purity_upper

/-! A change of Bernoulli measure keeps the Weyl-coefficient estimate at the
single density used to define admissibility, even when the mask is enlarged. -/

noncomputable section
namespace Nonadditivity.NonadditiveSingleWeight

open Channels Collision Filter
open scoped Matrix MatrixOrder ComplexOrder Topology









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

/-! A change of Bernoulli measure keeps the Weyl-coefficient estimate at the
single density used to define admissibility, even when the mask is enlarged. -/


open Nonadditivity
open Nonadditivity.NonadditiveSingleWeight

open Channels Collision Filter
open scoped Matrix MatrixOrder ComplexOrder Topology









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






variable {m : ℕ} {d L : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype L] [Nonempty L] [DecidableEq L] (W : L → Matrix d d ℂ)
  (hcard : Fintype.card L = Fintype.card d ^ 2)
  (horth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0)
  (ρ : Entropy.DensityMatrix d) (σ : (Fin m → Bool) → Entropy.DensityMatrix d)
  (supp : L → Finset (Fin m))
  (hmask : ∀ t j, ((σ t).matrix * W j).trace =
    if ∀ i ∈ supp j, t i = true then (ρ.matrix * W j).trace else 0)

include hcard horth hmask

theorem solution (hm : 0 < m) {u v k K l η : ℝ} (hk : 0 ≤ k)
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (hK : K = 1+k*u) (hl : l = u*K/(1+k*u^2))
    (hrad : (∑ j, u^(supp j).card * Complex.normSq (ρ.matrix*W j).trace) ≤
      Real.exp ((m:ℝ)*(η+Real.log (1+k*u^2)/2))) :
    Real.log (∑ t, Tilt.maskMass v t * ((reciprocalTilt u v)⁻¹^(trueSites t).card *
      ((Fintype.card d:ℝ)*(σ t).purity)))/(m:ℝ) + l*Real.log (reciprocalTilt u v) ≤
      l*Real.log K - Real.log (1+k*u^2)/2 - Contact.binaryKL l v + η := by
  have hH : 0 < 1+k*u^2 := by positivity
  have hlpos : 0 < l := by rw [hl,hK]; positivity
  have hl1 : l < 1 := by
    rw [hl,hK,div_lt_one hH]
    linarith only [hu1]
  have upper := log_purity_upper W hcard horth ρ σ supp hmask hu hu1 hv hv1 hrad
  have scaled := (div_le_iff₀ (Nat.cast_pos.mpr hm : (0:ℝ)<m)).2
    (upper.trans_eq (mul_comm _ _))
  have kl := tilt_kl hu hu1 hv hv1 hlpos hl1
  have contact := Contact.bellContact k u hk hu hu1
  dsimp only at contact
  rw [←hK,←hl] at contact
  linarith only [scaled,kl,contact]
