-- Prove2me | Theorems.hex_fc.hex_ef.Thm_CollectivityEntanglement_lemma_21
-- name    : CollectivityEntanglement.lemma_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:45:04.480762+00:00
-- url     : https://prove2.me/theorems/fcefc0ad-2428-5ab5-b6be-44f40060460b
-- title:
--   Lemma 21 — uniform energy-defect bound
-- statement:
--   Let E_s be the ground-state energy of H_F and W := Tr(FF†). If f = ‖F‖ ≤ 1/2 then 0 ≤ ε_def := E_s − E_b ≤ 2f^2W; consequently, for any normalized spin ground state |Ω_F⟩, Σ_k⟨Ω_F|J†Q^b_kJ|Ω_F⟩ ≤ 3f^2W.
--
--   Differences from the source:
--   - encoding: normalized pure ground state |Ω_F⟩ → IsGroundVec: unit eigenvector for the lowest eigenvalue E₀(H_F) (degenerate ground spaces allowed); reason: same instances
--   - encoding: bosonic Fock space of the 2N_h modes, J, Q^b_k = 1 − |ϕ_k⟩⟨ϕ_k| → finite-particle Fock space as polynomials with the Fischer product; ⟨ψ|J†Q^b_kJ|ψ⟩ = ‖Jψ‖² − ‖(⟨ϕ_k| ⊗ 1)Jψ‖² in the rotated modes; the statement for the mode pairs of every singular-value decomposition of F; reason: Jψ has finitely many particles, so no unbounded operators are needed; the paper fixes one SVD
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Lemma 21, p. 81 (PDF 96)

import Mathlib
import Definitions.hex_71.hex_c3.Def_CollectivityEntanglement_Boson

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Lemma 21 (Supplementary p. 81, PDF 96). Let `E_s` be the ground-state energy of `H_F` and
`W := Tr(FF†)`. If `f = ‖F‖ ≤ 1/2` then `0 ≤ ε_def := E_s − E_b ≤ 2f²W`; consequently, for every
normalized spin ground state `|Ω_F⟩`, `Σ_k ⟨Ω_F|J†Q^b_kJ|Ω_F⟩ ≤ 3f²W` (for the mode pairs of any
singular-value decomposition of `F`). -/
theorem lemma_21 (D ℓ : ℕ) (α : ℝ) (hD : 1 ≤ D) (hα0 : 0 ≤ α) (hαD : α < D) (hℓ : 2 ≤ ℓ)
    (hev : Even ℓ) (hf : fF D ℓ α ≤ 1 / 2) :
    0 ≤ E0 (HF D ℓ α) - Eb D ℓ α ∧ E0 (HF D ℓ α) - Eb D ℓ α ≤ 2 * fF D ℓ α ^ 2 * WF D ℓ α ∧
    ∀ (U V : Matrix (Fin (Nh D ℓ)) (Fin (Nh D ℓ)) ℂ) (s : Fin (Nh D ℓ) → ℝ),
      IsSVD (Fmat D ℓ α) U V s → ∀ ψ : Vec (microDims D ℓ 2), IsGroundVec (HF D ℓ α) ψ →
        ∑ k, QbExpect D ℓ U V s k ψ ≤ 3 * fF D ℓ α ^ 2 * WF D ℓ α := by sorry

end CollectivityEntanglement
