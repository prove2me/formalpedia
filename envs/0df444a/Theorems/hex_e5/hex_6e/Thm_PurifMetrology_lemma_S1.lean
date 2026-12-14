-- Prove2me | Theorems.hex_e5.hex_6e.Thm_PurifMetrology_lemma_S1
-- name    : PurifMetrology.lemma_S1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:29:12.474721+00:00
-- url     : https://prove2.me/theorems/e56ebfe7-e815-50fa-9ead-56039a49a3d2
-- title:
--   Lemma S1 — high fidelity of $\psi_{\theta,U}$ and $\psi_{\theta^0,U^0}$ forces $\theta\approx\theta^0$ and $U\approx U^0$ in $\mathrm{PU}(r)$, uniformly on $\overline\Theta$
-- statement:
--   Assume Appendix A (1)–(9). Let |ψ_θ,U⟩ = Σ_{j≤r} √λ_j,θ |e_j,θ⟩ ⊗ U|j⟩ (Eq. (C2)) for θ in Θ⋄ and U ∈ U(r). For every κ₁ > 0 there is η > 0 such that for all (θ, U), (θ⁰, U⁰) ∈ Θ̄ × PU(r): if 1 − |⟨ψ_θ,U|ψ_θ⁰,U⁰⟩|² < η, then ‖θ − θ⁰‖ < κ₁ and d_PU(U, U⁰) < κ₁.
--
--   Differences from the source:
--   - reading: (9): ρθ "along with all regularity assumptions (except (1))" extends from Θ to Θ⋄ ⊇ Θ̄; (7), (8) uniform constants → AppendixA_Thm2: Θ open bounded; Θd open bounded with closure Θ ⊆ Θd; (2)–(6) and the uniform bounds (7) c ≤ λ_i and (8) a•1 ⪯ J(ρθ) ⪯ b•1 (a, b, c > 0) on Θd; reason: (9) says every regularity assumption except (1), so also (7) and (8), holds on Θ⋄; this is what makes the statements on Θ̄ meaningful
--   - encoding: U, Ǔ ∈ PU(r) = U(r)/U(1), d_PU(U, U0) = min_α ‖U − U0 e^{iα}‖ (‖·‖ = ‖·‖∞) → U : Matrix.unitaryGroup (Fin r) ℂ; dPU U U0 = ⨅ α : ℝ, ‖U − exp(iα) • U0‖ with the operator norm of toEuclideanCLM; equality in PU(r) = PhaseEq (equal up to a phase); reason: dPU and PhaseEq are invariant under phases, so they are functions on PU(r); the infimum over the circle is attained, so ⨅ is the min
--   - reading: ρθ ∈ ℝ^{d×d} (Appendix A (2)) → complex d×d density matrices ρ θ : Matrix (Fin d) (Fin d) ℂ with unit trace; reason: the paper treats ρθ as a quantum state with Hermitian (complex) operators throughout (Eqs. (4), (11)); the real case is included
--   - encoding: Appendix A (2) ρθ is C³ and (3) ρθ has rank r with distinct positive eigenvalues, (4) the C³ eigen-decomposition → SpectralOn: orthonormal e_i, ρ θ = Σ_i λ_i |e_i⟩⟨e_i|, λ_i > 0 for the r support indices (indices from 0: i < r), λ_i = 0 otherwise, distinct positive λ_i, λ_i and e_i C³ on the set; r ≤ d as a binder; reason: (2), the rank and positivity of (3) follow from (4) with C³ data and are not repeated; r ≤ d is implied by rank r and only types the support indices
-- source:
--   arXiv:2605.03975v3, Lemma S1, SM p. 3 (PDF 11)

import Mathlib
import Definitions.hex_ad.hex_ee.Def_PurifMetrology_Regularity
import Definitions.hex_32.hex_60.Def_PurifMetrology_paramC

namespace PurifMetrology

open Matrix

/-- **Lemma S1** (arXiv:2605.03975v3, SM p. 3, PDF 11).  Under Appendix A (1)–(9): given
`κ₁ > 0` there is `η > 0` such that for all `(θ, U), (θ⁰, U⁰) ∈ Θ̄ × PU(r)`,
`1 − |⟨ψ_{θ,U}|ψ_{θ⁰,U⁰}⟩|² < η` implies `‖θ − θ⁰‖ < κ₁` and `d_PU(U, U⁰) < κ₁`. -/
theorem lemma_S1 {m d r : ℕ} (hrd : r ≤ d)
    (Θ Θd : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hA : AppendixA_Thm2 Θ Θd ρ r lam e) :
    ∀ κ₁ : ℝ, 0 < κ₁ → ∃ η : ℝ, 0 < η ∧
      ∀ θ ∈ closure Θ, ∀ θ₀ ∈ closure Θ, ∀ U U₀ : Matrix.unitaryGroup (Fin r) ℂ,
        infidelity (purU hrd lam e θ U) (purU hrd lam e θ₀ U₀) < η →
          ‖θ - θ₀‖ < κ₁ ∧ dPU (U : Matrix (Fin r) (Fin r) ℂ) U₀ < κ₁ := by sorry

end PurifMetrology
