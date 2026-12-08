-- Prove2me | Theorems.hex_f0.hex_83.Thm_SymBreakQGT_proposition_I_11
-- name    : SymBreakQGT.proposition_I_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:10:51.471897+00:00
-- url     : https://prove2.me/theorems/f083883d-197e-59d9-a31a-8f8e88c6566c
-- title:
--   Proposition I.11 — typical concentration ε^{atyp}_n ≤ C₁ n^{C₂} e^{−C₃ n^{2α−1}}
-- statement:
--   **Proposition I.11** (typical concentration; arXiv:2609.11926v3, SM p. 52). For any `α ∈ (1/2, 1)`
--   there are constants `C₁, C₂, C₃ > 0` with `ε^{atyp}_n = Σ_{λ ∉ Λ_n} p_{λ,n} ≤ C₁ n^{C₂} e^{−C₃ n^{2α−1}}`
--   for all `n` (I.80).
--
--   Differences from the source:
--   - encoding: partitions λ ⊢ n with ℓ(λ) ≤ d, s_λ, dim K_λ → published OneHalfDeFinetti.Par, schur (sum over semistandard tableaux), dimV (number of standard tableaux); reason: combinatorial formulas for the Schur polynomial and dim K_λ
--   - reading: p_{λ,n} = Z_λ dim K_λ with Z_λ = Tr π_λ(ρ₀) (Schur–Weyl blocks, Fact I.7) → pLam μ λ = dim K_λ · s_λ(μ); reason: Tr π_λ(ρ₀) = s_λ(μ) (Weyl character formula); Fact I.7 is quoted
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Proposition I.11, SM p. 52 (PDF 62)

import Mathlib
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Proposition I.11** (typical concentration; arXiv:2609.11926v3, SM p. 52). For any `α ∈ (1/2, 1)`
there are constants `C₁, C₂, C₃ > 0` with `ε^{atyp}_n = Σ_{λ ∉ Λ_n} p_{λ,n} ≤ C₁ n^{C₂} e^{−C₃ n^{2α−1}}`
for all `n` (I.80). -/
theorem proposition_I_11 {D : ℕ} (μ : Fin D → ℝ) (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) (α : ℝ) (hα : α ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ ∀ n : ℕ,
      epsAtyp μ α n ≤ C₁ * (n : ℝ) ^ C₂ * Real.exp (-(C₃ * (n : ℝ) ^ (2 * α - 1))) := by sorry

end SymBreakQGT
