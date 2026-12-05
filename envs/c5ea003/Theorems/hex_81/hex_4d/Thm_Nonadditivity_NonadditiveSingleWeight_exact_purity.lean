-- Prove2me | Theorems.hex_81.hex_4d.Thm_Nonadditivity_NonadditiveSingleWeight_exact_purity
-- name    : Nonadditivity.NonadditiveSingleWeight.exact_purity
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:21:37.547215+00:00
-- url     : https://prove2.me/theorems/814d0905-1ba7-535c-9589-ac7142013089
-- title:
--   Exact tilted purity at any new mask density in terms of the original
-- statement:
--   Exact tilted purity at any new mask density in terms of the original
--   single Weyl moment. No bound at a neighbouring Weyl weight enters.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/NonadditiveSingleWeight.lean#L43-L62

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

theorem Nonadditivity.NonadditiveSingleWeight.exact_purity {u v : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) :
    (∑ t, Tilt.maskMass v t * ((reciprocalTilt u v)⁻¹^(trueSites t).card *
      ((Fintype.card d:ℝ)*(σ t).purity))) =
    ((1-v)/(1-u))^m * ∑ j, u^(supp j).card * Complex.normSq (ρ.matrix*W j).trace := by sorry
