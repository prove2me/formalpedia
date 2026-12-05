-- Prove2me | solution 1 for Nonadditivity.NonadditiveSingleWeight.exact_purity
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:21:43.93708+00:00
-- url     : https://prove2.me/submissions/88dc66f6-4e35-43b5-93b0-bda95ae9b3ed

import Mathlib.Analysis.Convex.Slope
import Definitions.hex_f0.hex_8d.Def_CapacityGap_NonadditiveSingleWeight
import Theorems.hex_e3.hex_b9.Thm_Nonadditivity_Collision_exact_tilted_purity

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

/-! A change of Bernoulli measure keeps the Weyl-coefficient estimate at the
single density used to define admissibility, even when the mask is enlarged. -/


open Nonadditivity
open Nonadditivity.NonadditiveSingleWeight

open Channels Collision Filter
open scoped Matrix MatrixOrder ComplexOrder Topology










variable {m : ℕ} {d L : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype L] [Nonempty L] [DecidableEq L] (W : L → Matrix d d ℂ)
  (hcard : Fintype.card L = Fintype.card d ^ 2)
  (horth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0)
  (ρ : Entropy.DensityMatrix d) (σ : (Fin m → Bool) → Entropy.DensityMatrix d)
  (supp : L → Finset (Fin m))
  (hmask : ∀ t j, ((σ t).matrix * W j).trace =
    if ∀ i ∈ supp j, t i = true then (ρ.matrix * W j).trace else 0)

include hcard horth hmask

theorem solution {u v : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) :
    (∑ t, Tilt.maskMass v t * ((reciprocalTilt u v)⁻¹^(trueSites t).card *
      ((Fintype.card d:ℝ)*(σ t).purity))) =
    ((1-v)/(1-u))^m * ∑ j, u^(supp j).card * Complex.normSq (ρ.matrix*W j).trace := by
  have hK := reciprocalTilt_pos hu hu1 hv hv1
  have hdiv : v/reciprocalTilt u v = u*(1-v)/(1-u) := by
    dsimp [reciprocalTilt]
    field_simp [hv.ne',hu.ne',(sub_pos.mpr hu1).ne',(sub_pos.mpr hv1).ne']
  have hx : 1-v+v/reciprocalTilt u v = (1-v)/(1-u) := by
    rw [hdiv]
    field_simp [(sub_pos.mpr hu1).ne']
    ring
  have hw : (v/reciprocalTilt u v)/((1-v)/(1-u)) = u := by
    rw [hdiv]
    field_simp [(sub_pos.mpr hu1).ne',(sub_pos.mpr hv1).ne']
  simpa only [hx,hw] using
    exact_tilted_purity W hcard horth ρ σ supp hmask hv.le hv1 hK
