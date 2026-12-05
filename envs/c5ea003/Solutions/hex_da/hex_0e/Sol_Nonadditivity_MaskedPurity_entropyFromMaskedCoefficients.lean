-- Prove2me | solution 1 for Nonadditivity.MaskedPurity.entropyFromMaskedCoefficients
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:28:58.96268+00:00
-- url     : https://prove2.me/submissions/6ab9e274-a3d2-4b98-9b29-2763f00c75fd

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_88.hex_83.Thm_Nonadditivity_MaskedPurity_parseval
import Theorems.hex_f8.hex_01.Thm_Nonadditivity_Tilt_entropyDeficitFromMoment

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

/-! Conditional entropy of physical states from their surviving Weyl coefficients. -/

open Nonadditivity
open Nonadditivity.MaskedPurity

open Entropy
open scoped Matrix ComplexConjugate ComplexOrder

variable {d V : Type*} [Fintype d] [Nonempty d] [DecidableEq d]
  [Fintype V] [Nonempty V] [DecidableEq V]

theorem solution {m : ℕ} (W : V → Matrix d d ℂ)
    (hcard : Fintype.card V = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (ρ : DensityMatrix d) (σ : (Fin m → Bool) → DensityMatrix d)
    (support : V → Finset (Fin m))
    (hmask : ∀ b i, ((σ b).matrix * W i).trace =
      if ∀ j ∈ support i, b j = true then (ρ.matrix * W i).trace else 0)
    {v w R : ℝ} (hv : 0 < v) (hv' : v < 1) (hw : 0 < w) (hw' : w < 1)
    (hmoment : (∑ i, w ^ (support i).card * Complex.normSq (ρ.matrix * W i).trace) ≤ Real.exp R) :
    (∑ b, Tilt.maskMass v b * (Real.log (Fintype.card d) - (σ b).vonNeumann)) ≤
      (m:ℝ) * (v * Real.log (v/w) + (1-v) * Real.log ((1-v)/(1-w))) + R := by
  let a := fun i => Complex.normSq (ρ.matrix * W i).trace
  have hpurity (b : Fin m → Bool) :
      (∑ i, (if ∀ j ∈ support i, b j = true then (1:ℝ) else 0) * a i) =
      (Fintype.card d : ℝ) * (σ b).purity := by
    rw [parseval W hcard horth]
    apply Finset.sum_congr rfl
    intro i _
    rw [hmask]
    split_ifs <;> simp [a]
  have hd : 0 < (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos
  apply Tilt.entropyDeficitFromMoment support a _ hv hv' hw hw' _ _ hmoment
  · intro b
    rw [hpurity]
    exact mul_pos hd (σ b).purity_pos
  · intro b
    rw [hpurity, Real.log_mul hd.ne' (σ b).purity_pos.ne']
    linarith only [(σ b).vonNeumann_ge_neg_log_purity]
