-- Prove2me | Theorems.hex_e3.hex_76.Thm_SchmidtNonAdd_corollary_1
-- name    : SchmidtNonAdd.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:09.649988+00:00
-- url     : https://prove2.me/theorems/e376612b-a091-5b5f-8e8b-f66be007c3d0
-- title:
--   Corollary 1 — the coherence rank does not increase under DIO pure-state transformations
-- statement:
--   Let $\Lambda:M_d\to M_{d'}$ be a DIO map and let $\psi\in\mathbb C^d$, $\tau\in\mathbb C^{d'}$ be unit vectors with $\Lambda(|\psi\rangle\langle\psi|)=|\tau\rangle\langle\tau|$. Then $r_c(\tau)\le r_c(\psi)$.
--
--   Differences from the source:
--   - reading: 'monotonically decreasing' → non-increasing: r_c(τ) ≤ r_c(ψ); reason: the standard meaning of a monotone; strict decrease is false for the identity map
-- source:
--   Q. Yue and E. Chitambar, The Zero-error Entanglement Cost is Highly Non-Additive, arXiv:1808.10516v1, Corollary 1, p. 4 (PDF p. 4)

import Mathlib
import Definitions.hex_a3.hex_ad.Def_SchmidtNonAdd_Coherence

open Filter Topology
open scoped Matrix ComplexOrder

noncomputable section

namespace SchmidtNonAdd

/-- arXiv:1808.10516v1, Corollary 1 (p. 4): the coherence rank does not increase under DIO pure-state
transformations: if a DIO map `Λ : M_d → M_{d'}` sends `|ψ⟩⟨ψ|` to `|τ⟩⟨τ|`, then
`r_c(τ) ≤ r_c(ψ)`. -/
theorem corollary_1 (d d' : ℕ) (Λ : QAlgorithms.Superop (Fin d) (Fin d')) (hΛ : IsDIO Λ)
    (ψ : Fin d → ℂ) (τ : Fin d' → ℂ) (hψ : IsUnitVec ψ) (hτ : IsUnitVec τ)
    (hmap : Λ (proj ψ) = proj τ) :
    coherenceRankVec τ ≤ coherenceRankVec ψ := by sorry

end SchmidtNonAdd
