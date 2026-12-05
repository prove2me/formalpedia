-- Prove2me | Definitions.hex_f0.hex_8d.Def_CapacityGap_NonadditiveSingleWeight
-- name    : CapacityGap_NonadditiveSingleWeight
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:10:52.862487+00:00
-- url     : https://prove2.me/theorems/f08d8d9e-5ea4-52d8-b609-7c9e91aea771
-- title:
--   A change of Bernoulli measure keeps the Weyl-coefficient estimate at the
-- statement:
--   A change of Bernoulli measure keeps the Weyl-coefficient estimate at the
--   single density used to define admissibility, even when the mask is enlarged.
--
--   Reciprocal of the Bernoulli change-of-measure tilt.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/NonadditiveSingleWeight.lean

import Definitions.hex_fb.hex_da.Def_CapacityGap_CollisionAffinity
import Definitions.hex_47.hex_25.Def_CapacityGap_MaskWindow
import Mathlib.Analysis.Convex.Slope

/-! A change of Bernoulli measure keeps the Weyl-coefficient estimate at the
single density used to define admissibility, even when the mask is enlarged. -/

noncomputable section
namespace Nonadditivity.NonadditiveSingleWeight

open Channels Collision Filter
open scoped Matrix MatrixOrder ComplexOrder Topology

/-- Reciprocal of the Bernoulli change-of-measure tilt. -/
def reciprocalTilt (u v : ℝ) : ℝ := v * (1-u) / (u*(1-v))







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


