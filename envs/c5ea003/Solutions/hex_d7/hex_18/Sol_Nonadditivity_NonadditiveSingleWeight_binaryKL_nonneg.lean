-- Prove2me | solution 1 for Nonadditivity.NonadditiveSingleWeight.binaryKL_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:21:38.325033+00:00
-- url     : https://prove2.me/submissions/afd44700-8a1c-4d78-bd3d-47f8981a407c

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

theorem solution {l v : ℝ} (hl : 0 < l) (hl1 : l < 1)
    (hv : 0 < v) (hv1 : v < 1) : 0 ≤ Contact.binaryKL l v := by
  have hc := sub_pos.mpr hl1
  have hd := sub_pos.mpr hv1
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hv hl)) hl.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hd hc)) hc.le
  have eq : l*(v/l-1)+(1-l)*((1-v)/(1-l)-1) = 0 := by
    field_simp [hl.ne',hc.ne']
    ring
  simp only [Contact.binaryKL,Real.log_div hl.ne' hv.ne',Real.log_div hc.ne' hd.ne']
  rw [Real.log_div hv.ne' hl.ne'] at h₁
  rw [Real.log_div hd.ne' hc.ne'] at h₂
  linarith only [h₁,h₂,eq]
