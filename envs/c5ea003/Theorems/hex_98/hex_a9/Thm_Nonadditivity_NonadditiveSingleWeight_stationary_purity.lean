-- Prove2me | Theorems.hex_98.hex_a9.Thm_Nonadditivity_NonadditiveSingleWeight_stationary_purity
-- name    : Nonadditivity.NonadditiveSingleWeight.stationary_purity
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:21:37.35778+00:00
-- url     : https://prove2.me/theorems/98a93693-a5ae-5549-9a74-cd1c06c239c1
-- title:
--   The manuscript's stationary-tilt bound, including the exact penalty
-- statement:
--   The manuscript's stationary-tilt bound, including the exact penalty
--   away from the original mask density. This applies at the contact point as
--   well as on either side, and the radial hypothesis is only at u.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/NonadditiveSingleWeight.lean#L135-L158

import Mathlib.Analysis.Convex.Slope
import Definitions.hex_f0.hex_8d.Def_CapacityGap_NonadditiveSingleWeight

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

theorem Nonadditivity.NonadditiveSingleWeight.stationary_purity (hm : 0 < m) {u v k K l η : ℝ} (hk : 0 ≤ k)
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (hK : K = 1+k*u) (hl : l = u*K/(1+k*u^2))
    (hrad : (∑ j, u^(supp j).card * Complex.normSq (ρ.matrix*W j).trace) ≤
      Real.exp ((m:ℝ)*(η+Real.log (1+k*u^2)/2))) :
    Real.log (∑ t, Tilt.maskMass v t * ((reciprocalTilt u v)⁻¹^(trueSites t).card *
      ((Fintype.card d:ℝ)*(σ t).purity)))/(m:ℝ) + l*Real.log (reciprocalTilt u v) ≤
      l*Real.log K - Real.log (1+k*u^2)/2 - Contact.binaryKL l v + η := by sorry
