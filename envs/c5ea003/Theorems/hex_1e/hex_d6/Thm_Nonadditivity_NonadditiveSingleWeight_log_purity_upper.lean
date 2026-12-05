-- Prove2me | Theorems.hex_1e.hex_d6.Thm_Nonadditivity_NonadditiveSingleWeight_log_purity_upper
-- name    : Nonadditivity.NonadditiveSingleWeight.log_purity_upper
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:21:37.121195+00:00
-- url     : https://prove2.me/theorems/1ed6c65c-a0d2-5251-a1fa-a8059ed1ba6a
-- title:
--   Logarithmic form of the exact identity with an upper bound on the
-- statement:
--   Logarithmic form of the exact identity with an upper bound on the
--   Weyl moment at the sole prescribed weight.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/NonadditiveSingleWeight.lean#L64-L90

import Mathlib.Analysis.Convex.Slope
import Definitions.hex_f0.hex_8d.Def_CapacityGap_NonadditiveSingleWeight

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

theorem Nonadditivity.NonadditiveSingleWeight.log_purity_upper {u v B : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1)
    (hrad : (∑ j, u^(supp j).card * Complex.normSq (ρ.matrix*W j).trace) ≤
      Real.exp ((m:ℝ)*B)) :
    Real.log (∑ t, Tilt.maskMass v t * ((reciprocalTilt u v)⁻¹^(trueSites t).card *
      ((Fintype.card d:ℝ)*(σ t).purity))) ≤
    (m:ℝ)*(Real.log ((1-v)/(1-u)) + B) := by sorry
