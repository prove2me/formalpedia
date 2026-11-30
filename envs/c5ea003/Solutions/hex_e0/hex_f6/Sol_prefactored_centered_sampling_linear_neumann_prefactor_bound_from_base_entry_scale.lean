-- Prove2me | solution 1 for prefactored_centered_sampling_linear_neumann_prefactor_bound_from_base_entry_scale
-- status  : ACCEPTED   (prove)
-- author  : @tianyipeng
-- created : 2026-06-20T18:45:20.154218+00:00
-- url     : https://prove2.me/submissions/46d6f043-fd10-446d-9a3c-babb3edcc6bf

import Definitions.hex_1e.hex_aa.Def_matrix_completion_neumann
open MatrixCompletion
open scoped Classical BigOperators

private theorem spectralNorm_smul {n₁ n₂ : Nat} (c : ℝ) (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    spectralNorm (c • X) = |c| * spectralNorm X := by
  unfold spectralNorm
  rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs]

private theorem entrySupNorm_nonneg {n₁ n₂ : Nat} (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    0 ≤ entrySupNorm X := by
  unfold entrySupNorm
  exact Real.iSup_nonneg (fun _ => Real.iSup_nonneg (fun _ => abs_nonneg _))

theorem solution
    (Cfixed Cbase : ℝ) :
    0 < Cfixed → 0 < Cbase →
    ∃ Cpref : ℝ, 0 < Cpref ∧
      ∀ (β lam : ℝ), 2 < β → 1 ≤ lam →
      ∀ (n₁ n₂ r m : ℕ) (μ₀ μ₁ : ℝ),
        0 < n₁ → 0 < n₂ → 0 < r → m ≤ n₁ * n₂ →
        1 ≤ μ₀ → 1 ≤ μ₁ →
        ∀ (Omega : Finset (Fin n₁ × Fin n₂))
          (B Y : Matrix (Fin n₁) (Fin n₂) ℝ),
        Y =
          (((m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)))⁻¹ *
              (1 - 2 * ((m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))))) •
            centeredSamplingFluctuation Omega
              ((m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) B →
        entrySupNorm B ≤
          Cbase * μ₁ *
            Real.sqrt ((r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) *
              (μ₀ * (r : ℝ) / (↑(max n₁ n₂))) →
        CenteredSamplingSpectralBound Omega
            ((m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) B
            (Cfixed * Real.sqrt
              ((β * (↑(max n₁ n₂)) *
                  Real.log (↑(max n₁ n₂))) /
                ((m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)))) *
              entrySupNorm B) →
        spectralNorm Y ≤
          Cpref * Cbase *
            |(((m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)))⁻¹) *
              (1 - 2 * ((m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))))| *
            μ₁ * Real.sqrt ((r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) *
            (μ₀ * (r : ℝ) / (↑(max n₁ n₂))) *
            Real.sqrt
              ((β * (↑(max n₁ n₂)) *
                  Real.log (↑(max n₁ n₂))) /
                ((m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)))) := by
  intro hCf hCb
  refine ⟨Cfixed, hCf, ?_⟩
  intro β lam _ _ n₁ n₂ r m μ₀ μ₁ _ _ _ _ _ _ Omega B Y hY hEB hSB
  unfold CenteredSamplingSpectralBound at hSB
  rw [hY, spectralNorm_smul]
  set c : ℝ := ((m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)))⁻¹ *
      (1 - 2 * ((m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)))) with hc
  set sb : ℝ := Real.sqrt ((β * (↑(max n₁ n₂)) * Real.log (↑(max n₁ n₂))) /
      ((m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)))) with hsb
  have hfac : 0 ≤ |c| * (Cfixed * sb) := by positivity
  calc |c| * spectralNorm (centeredSamplingFluctuation Omega ((m:ℝ)/((n₁:ℝ)*(n₂:ℝ))) B)
      ≤ |c| * (Cfixed * sb * entrySupNorm B) :=
        mul_le_mul_of_nonneg_left hSB (abs_nonneg _)
    _ = (|c| * (Cfixed * sb)) * entrySupNorm B := by ring
    _ ≤ (|c| * (Cfixed * sb)) *
          (Cbase * μ₁ * Real.sqrt ((r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) *
            (μ₀ * (r : ℝ) / (↑(max n₁ n₂)))) :=
        mul_le_mul_of_nonneg_left hEB hfac
    _ = Cfixed * Cbase * |c| * μ₁ * Real.sqrt ((r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) *
          (μ₀ * (r : ℝ) / (↑(max n₁ n₂))) * sb := by ring
