-- Prove2me | solution 1 for Nonadditivity.NonadditiveSingleWeight.log_purity_upper
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:22:19.217325+00:00
-- url     : https://prove2.me/submissions/3cfce752-1de3-43fb-b0e7-af1d74cf85b3

import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_81.hex_4d.Thm_Nonadditivity_NonadditiveSingleWeight_exact_purity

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

theorem solution {u v B : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1)
    (hrad : (∑ j, u^(supp j).card * Complex.normSq (ρ.matrix*W j).trace) ≤
      Real.exp ((m:ℝ)*B)) :
    Real.log (∑ t, Tilt.maskMass v t * ((reciprocalTilt u v)⁻¹^(trueSites t).card *
      ((Fintype.card d:ℝ)*(σ t).purity))) ≤
    (m:ℝ)*(Real.log ((1-v)/(1-u)) + B) := by
  let F := ∑ t, Tilt.maskMass v t * ((reciprocalTilt u v)⁻¹^(trueSites t).card *
      ((Fintype.card d:ℝ)*(σ t).purity))
  have hK := reciprocalTilt_pos hu hu1 hv hv1
  have term (t : Fin m → Bool) : 0 < Tilt.maskMass v t *
      ((reciprocalTilt u v)⁻¹^(trueSites t).card*((Fintype.card d:ℝ)*(σ t).purity)) := by
    have hmass : 0 < Tilt.maskMass v t := Finset.prod_pos fun i _ => by
      cases t i <;> simp [hv,hv1]
    exact mul_pos hmass (mul_pos (pow_pos (inv_pos.mpr hK) _)
      (mul_pos (by exact_mod_cast Fintype.card_pos) (σ t).purity_pos))
  have hF : 0 < F := Finset.sum_pos (fun t _ => term t) Finset.univ_nonempty
  have hratio := div_pos (sub_pos.mpr hv1) (sub_pos.mpr hu1)
  change Real.log F ≤ _
  have upper : F ≤ ((1-v)/(1-u))^m * Real.exp ((m:ℝ)*B) :=
    (exact_purity W hcard horth ρ σ supp hmask hu hu1 hv hv1).le.trans
      (mul_le_mul_of_nonneg_left hrad (pow_nonneg hratio.le _))
  have h := Real.log_le_log hF upper
  rw [Real.log_mul (pow_pos hratio _).ne' (Real.exp_pos _).ne',Real.log_pow,Real.log_exp] at h
  linarith only [h]
