-- Prove2me | Theorems.hex_f0.hex_3c.Thm_SymBreakQGT_lemma_C_5
-- name    : SymBreakQGT.lemma_C_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:10:52.734815+00:00
-- url     : https://prove2.me/theorems/f03ce9aa-5a59-5f60-bd44-e31e7f1242e6
-- title:
--   Lemma C.5 — the limit Gaussian model has the same f_q-QFI as the unitary model; F_{Φ^ρ,√rC} = rF_{Φ^ρ,C}
-- statement:
--   **Lemma C.5** (f_q-QFI of the limit Gaussian model; arXiv:2609.11926v3, SM p. 18). In the notation of
--   Theorem C.3 / K.8 with `r = 1` — `ρ = Σ_k μ_k |k⟩⟨k|`, `J = {(k, l) : μ_k > μ_l} ≠ ∅`, the `|J|`-mode
--   thermal state `Φ^ρ` (K.48) with covariance matrix `σ`, and `C_{(k,l),i} = i√(μ_k − μ_l) ⟨l|X_i|k⟩` —
--   for each `q ∈ (0, 1)`, `F^{f_q}_{Φ^ρ,C} = F^{f_q}_ρ` (the f_q-QFI of the unitary model with tangents
--   `i[X_i, ρ]`); moreover, for `r ≥ 0`, `F^{f_q}_{Φ^ρ,√r C} = r F^{f_q}_{Φ^ρ,C}`.
--
--   Differences from the source:
--   - encoding: the eigenvalue decomposition ρ = Σ μ_k|k⟩⟨k| (non-unique for degenerate spectra) → every eigen-decomposition (μ, e) with IsEigenDecomp; reason: the paper's choice is arbitrary; the statement holds for each
--   - encoding: Z ∈ K_hor, F_hor = Γ_s(K_hor), Φ_Z → coordinates z_kl, (k,l) ∈ J = {μ_k > μ_l}, in the basis E_kl (I.33); F_hor is the |J|-mode Fock space; reason: (I.33)-(I.34) give the identification; ‖Z‖² = Σ|z_kl|²
--   - reading: F^{f_q}_{Φ,C}, the f_q-QFI of the Gaussian shift model (G.31) → the closed form 2Kᵀ(σ − itΩ)⁻¹K, t = 2q − 1, of (G.34); reason: the paper derives (G.34) for every Gaussian shift model; the infinite-dimensional f_q-QFI is not available in the library
--   - encoding: Gaussian state with displacement vector and covariance matrix σ (σ + iΩ ≥ 0) → gaussState σ m: the operator with characteristic function exp(iξᵀm − ¼ξᵀσξ) (Weyl inversion), with IsPhysicalCov σ; reason: a Gaussian state is determined by its first and second moments
--   - encoding: the covariance matrix σ of Φ^ρ → any σ, m with IsGaussianState (Phi0 μ) σ m; reason: Φ^ρ is Gaussian; its covariance is unique
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Lemma C.5, SM p. 18 (PDF 28)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_7f.hex_c1.Def_SymBreakQGT_MetricQGT
import Definitions.hex_5c.hex_33.Def_SymBreakQGT_Gaussian
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma C.5** (f_q-QFI of the limit Gaussian model; arXiv:2609.11926v3, SM p. 18). In the notation of
Theorem C.3 / K.8 with `r = 1` — `ρ = Σ_k μ_k |k⟩⟨k|`, `J = {(k, l) : μ_k > μ_l} ≠ ∅`, the `|J|`-mode
thermal state `Φ^ρ` (K.48) with covariance matrix `σ`, and `C_{(k,l),i} = i√(μ_k − μ_l) ⟨l|X_i|k⟩` —
for each `q ∈ (0, 1)`, `F^{f_q}_{Φ^ρ,C} = F^{f_q}_ρ` (the f_q-QFI of the unitary model with tangents
`i[X_i, ρ]`); moreover, for `r ≥ 0`, `F^{f_q}_{Φ^ρ,√r C} = r F^{f_q}_{Φ^ρ,C}`. -/
theorem lemma_C_5 {d : Type} [Fintype d] [DecidableEq d] {ι : Type*} [Fintype ι]
    (ρ : Matrix d d ℂ) (hρ : IsState ρ) (μ : d → ℝ)
    (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (he : IsEigenDecomp ρ μ e)
    (hJ : ∃ k l, μ l < μ k)
    (X : ι → Matrix d d ℂ) (hX : ∀ i, (X i).IsHermitian)
    (σ : Matrix (JMode μ × Fin 2) (JMode μ × Fin 2) ℝ) (m : JMode μ × Fin 2 → ℝ)
    (hΦ : IsGaussianState (Phi0 μ) σ m) :
    (∀ q ∈ Set.Ioo (0 : ℝ) 1,
      gaussFqQFI σ (realK (qlanC μ e X)) q = fqQFI q ρ (fun i => Complex.I • (X i * ρ - ρ * X i))) ∧
    (∀ r : ℝ, 0 ≤ r → ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      gaussFqQFI σ (realK ((Real.sqrt r : ℂ) • qlanC μ e X)) q =
        (r : ℂ) • gaussFqQFI σ (realK (qlanC μ e X)) q) := by sorry

end SymBreakQGT
