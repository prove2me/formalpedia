-- Prove2me | solution 1 for linear_neumann_off_diagonal_coefficient_uniform_from_shifted_pointwise_tails
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-06-24T15:22:25.343873+00:00
-- url     : https://prove2.me/submissions/540aefbb-1662-4913-a5a9-b6712ac6a08a

import Mathlib.Data.Fintype.Order
import Definitions.hex_b1.hex_9d.Def_linear_neumann_offdiag_bernstein
import Theorems.hex_3b.hex_0e.Thm_bernoulli_event_probability_mono
import Theorems.hex_1b.hex_13.Thm_bernoulli_uniform_bound_over_matrix_indices_from_shifted_pointwise_tails
import Theorems.hex_c0.hex_18.Thm_sample_ratio_between_zero_and_one

open MatrixCompletion

/-!
Source: Candes--Recht, Section 6.2, Lemma 6.6, equations (6.15)--(6.17), and
the union bound immediately after (6.17).  This is the corrected coordinate
union bound: pointwise tails are requested at exponent `β + 2`, so the
`n₁n₂ ≤ n²` cardinality loss still leaves final failure `O(n^{-β})`.
-/

private lemma entrySupNorm_le_of_forall_abs_le {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) (B : ℝ)
    (h : ∀ w : Fin n₁ × Fin n₂, |X w.1 w.2| ≤ B) :
    entrySupNorm X ≤ B := by
  haveI : Nonempty (Fin n₁) := Fin.pos_iff_nonempty.mp hn₁
  haveI : Nonempty (Fin n₂) := Fin.pos_iff_nonempty.mp hn₂
  unfold entrySupNorm
  exact ciSup_le fun i => ciSup_le fun j => h (i, j)

theorem solution
    (Cpoint cpoint : ℝ) :
    0 < Cpoint → 0 < cpoint →
    ∃ Ccoef ccoef : ℝ, 0 < Ccoef ∧ 0 < ccoef ∧
      ∀ (β lam : ℝ), 2 < β → 1 ≤ lam →
      ∀ (n₁ n₂ r m : ℕ) (M : Matrix (Fin n₁) (Fin n₂) ℝ)
        (μ₀ μ₁ : ℝ) (S : SVD M r),
        0 < n₁ → 0 < n₂ → 0 < r → m ≤ n₁ * n₂ →
        1 ≤ μ₀ → 1 ≤ μ₁ →
        A0 S μ₀ → A1 S μ₁ →
        (m : ℝ) ≥
          lam * μ₁ * max (Real.sqrt μ₀) μ₁ *
            (↑(max n₁ n₂)) * (r : ℝ) *
              (β * Real.log (↑(max n₁ n₂))) →
        (∀ w : Fin n₁ × Fin n₂,
          bernoulliEventProb ((m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)))
              (fun Omega2 =>
                |linearNeumannOffDiagonalCoefficientMatrix Omega2 S
                    ((m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) w.1 w.2| ≤
                  Cpoint * μ₁ *
                    Real.sqrt ((r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) *
                      Real.sqrt
                        ((μ₀ * (↑(max n₁ n₂)) * (r : ℝ) *
                            (β * Real.log (↑(max n₁ n₂)))) / (m : ℝ))) ≥
            1 - cpoint * Real.rpow (↑(max n₁ n₂)) (-(β + 2))) →
        bernoulliEventProb ((m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)))
            (fun Omega2 =>
              LinearNeumannOffDiagonalCoefficientBound Omega2 S
                ((m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)))
                (Ccoef * μ₁ *
                  Real.sqrt ((r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) *
                    Real.sqrt
                      ((μ₀ * (↑(max n₁ n₂)) * (r : ℝ) *
                          (β * Real.log (↑(max n₁ n₂)))) / (m : ℝ)))) ≥
          1 - ccoef * Real.rpow (↑(max n₁ n₂)) (-β) := by
  intro hCpoint hcpoint
  rcases bernoulli_uniform_bound_over_matrix_indices_from_shifted_pointwise_tails
      Cpoint cpoint hCpoint hcpoint with
    ⟨Ccoef, ccoef, hCcoef, hccoef, hUniform⟩
  refine ⟨Ccoef, ccoef, hCcoef, hccoef, ?_⟩
  intro β lam hβ _hlam n₁ n₂ r m M μ₀ μ₁ S
    hn₁ hn₂ _hr hm _hμ₀ _hμ₁ _hA0 _hA1 _hmLower hPointwise
  rcases sample_ratio_between_zero_and_one n₁ n₂ m hn₁ hn₂ hm with
    ⟨hp_nonneg, hp_le_one⟩
  let p : ℝ := (m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))
  let scale : ℝ :=
    μ₁ * Real.sqrt ((r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) *
      Real.sqrt
        ((μ₀ * (↑(max n₁ n₂)) * (r : ℝ) *
            (β * Real.log (↑(max n₁ n₂)))) / (m : ℝ))
  have hPointwise' :
      ∀ w : Fin n₁ × Fin n₂,
        bernoulliEventProb p
            (fun Omega2 =>
              |linearNeumannOffDiagonalCoefficientMatrix Omega2 S
                  p w.1 w.2| ≤
                Cpoint * scale) ≥
          1 - cpoint * Real.rpow (↑(max n₁ n₂)) (-(β + 2)) := by
    intro w
    simpa [p, scale, mul_assoc] using hPointwise w
  have hUniformEvent :
      bernoulliEventProb p
          (fun Omega2 =>
            ∀ w : Fin n₁ × Fin n₂,
              |linearNeumannOffDiagonalCoefficientMatrix Omega2 S
                  p w.1 w.2| ≤
                Ccoef * scale) ≥
        1 - ccoef * Real.rpow (↑(max n₁ n₂)) (-β) :=
    hUniform β p scale hβ hp_nonneg hp_le_one n₁ n₂ hn₁ hn₂
      (fun w Omega2 =>
        linearNeumannOffDiagonalCoefficientMatrix Omega2 S p w.1 w.2)
      hPointwise'
  have hMono :
      bernoulliEventProb p
          (fun Omega2 =>
            ∀ w : Fin n₁ × Fin n₂,
              |linearNeumannOffDiagonalCoefficientMatrix Omega2 S
                  p w.1 w.2| ≤
                Ccoef * scale) ≤
        bernoulliEventProb p
          (fun Omega2 =>
            LinearNeumannOffDiagonalCoefficientBound Omega2 S p
              (Ccoef * scale)) := by
    refine bernoulli_event_probability_mono p _ _ hp_nonneg hp_le_one ?_
    intro Omega2 hAll
    exact entrySupNorm_le_of_forall_abs_le hn₁ hn₂
      (linearNeumannOffDiagonalCoefficientMatrix Omega2 S p)
      (Ccoef * scale) hAll
  simpa [p, scale, mul_assoc] using le_trans hUniformEvent hMono
