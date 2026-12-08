-- Prove2me | Theorems.hex_e8.hex_e3.Thm_SymBreakQGT_theorem_B_4
-- name    : SymBreakQGT.theorem_B_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:00:47.937553+00:00
-- url     : https://prove2.me/theorems/e8e35ccb-50d7-542b-a4de-7fbbd485df29
-- title:
--   Theorem B.4 — QFI near i.i.d. unitary models: (1/n)F^{f_q}_{ρ_n} ≥ F^{f_q}_σ − h_{q,η}(ε_n)𝒳 with explicit h_{q,η}
-- statement:
--   **Theorem B.4** (arXiv:2609.11926v3, SM p. 14). In the setting of Lemma B.3, let `X_1, …, X_p` be
--   Hermitian operators on `H` with `∂_iσ = i[σ, X_i]` and `∂_iρ_n = i[ρ_n, X_i^{[n]}]` (B.59). Then for
--   each `n`, `(1/n) F^{f_q}_{ρ_n} ≥ F^{f_q}_σ − h_{q,η}(ε_n) 𝒳` (B.60), with
--   `𝒳_ij = Tr((X_i − (Tr X_i/d) I)(X_j − (Tr X_j/d) I))` (B.61) and
--   `h_{q,η}(ε) = 8√10 R(R + 1)/δ_q² · √ε + 16 c_η/δ_q · ε`, `δ_q = min{q, 1 − q}` (B.62).
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H, H′ and states on them → ℂ^d, ℂ^{d′} for finite types d, d′; states are PSD trace-one matrices; reason: every finite-dimensional Hilbert space is unitarily ℂ^d
--   - encoding: Moore–Penrose quadratic form (A.9)-(A.10) in an eigenbasis of ρ → fqForm in Mathlib's eigenvector basis; reason: the value ⟨A, (J^{f_q}_ρ)⁺B⟩ does not depend on the basis
--   - encoding: matrix inequality A ≥ B in the positive-semidefinite order → (A − B).PosSemidef over ℂ (complex test vectors); reason: Loewner order on complex Hermitian matrices; same relation
--   - encoding: smooth families on an open Θ ⊂ ℝ^p and "for each n" (n a positive integer) → ContDiffOn ℝ ∞ on an open Θ ⊆ ℝ^ι, tangents by fderiv, n > 0; reason: literal
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Theorem B.4, SM p. 14 (PDF 24)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_7f.hex_c1.Def_SymBreakQGT_MetricQGT
import Definitions.hex_03.hex_d7.Def_SymBreakQGT_Cutoff

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Theorem B.4** (arXiv:2609.11926v3, SM p. 14). In the setting of Lemma B.3, let `X_1, …, X_p` be
Hermitian operators on `H` with `∂_iσ = i[σ, X_i]` and `∂_iρ_n = i[ρ_n, X_i^{[n]}]` (B.59). Then for
each `n`, `(1/n) F^{f_q}_{ρ_n} ≥ F^{f_q}_σ − h_{q,η}(ε_n) 𝒳` (B.60), with
`𝒳_ij = Tr((X_i − (Tr X_i/d) I)(X_j − (Tr X_j/d) I))` (B.61) and
`h_{q,η}(ε) = 8√10 R(R + 1)/δ_q² · √ε + 16 c_η/δ_q · ε`, `δ_q = min{q, 1 − q}` (B.62). -/
theorem theorem_B_4 {d : Type} [Fintype d] [DecidableEq d] {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (η : ℝ → ℝ) (R : ℝ) (hη : IsCutoff η R)
    (Θ : Set (ι → ℝ)) (hΘ : IsOpen Θ) (θ₀ : ι → ℝ) (hθ₀ : θ₀ ∈ Θ)
    (σθ : (ι → ℝ) → Matrix d d ℂ)
    (hσsmooth : ContDiffOn ℝ ∞ (fun θ (i j : d) => σθ θ i j) Θ)
    (hσstate : ∀ θ ∈ Θ, IsState (σθ θ))
    (X : ι → Matrix d d ℂ) (hX : ∀ i, (X i).IsHermitian)
    (hσtan : ∀ i, familyTangent σθ θ₀ i = Complex.I • (σθ θ₀ * X i - X i * σθ θ₀))
    (n : ℕ) (hn : 0 < n) (ρθ : (ι → ℝ) → Matrix (Fin n → d) (Fin n → d) ℂ)
    (hρsmooth : ContDiffOn ℝ ∞ (fun θ (i j : Fin n → d) => ρθ θ i j) Θ)
    (hρstate : ∀ θ ∈ Θ, IsState (ρθ θ))
    (hρtan : ∀ i, familyTangent ρθ θ₀ i =
      Complex.I • (ρθ θ₀ * siteSum (X i) n - siteSum (X i) n * ρθ θ₀)) :
    let δq : ℝ := min q (1 - q)
    let h : ℝ → ℝ := fun ε => 8 * Real.sqrt 10 * R * (R + 1) / δq ^ 2 * Real.sqrt ε +
      16 * cEta η / δq * ε
    let εn : ℝ := traceNorm (ρθ θ₀ - ShadowTomography.UpperBound.tensorPow (σθ θ₀) n) / 2
    let Xt : ι → Matrix d d ℂ := fun i => X i - ((X i).trace / (Fintype.card d : ℂ)) • 1
    let 𝒳 : Matrix ι ι ℂ := Matrix.of fun i j => (Xt i * Xt j).trace
    ((1 / (n : ℂ)) • fqQFI q (ρθ θ₀) (familyTangent ρθ θ₀) -
      (fqQFI q (σθ θ₀) (familyTangent σθ θ₀) - ((h εn : ℝ) : ℂ) • 𝒳)).PosSemidef := by sorry

end SymBreakQGT
