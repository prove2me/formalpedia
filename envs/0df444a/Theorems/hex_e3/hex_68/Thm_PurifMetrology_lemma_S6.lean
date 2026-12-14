-- Prove2me | Theorems.hex_e3.hex_68.Thm_PurifMetrology_lemma_S6
-- name    : PurifMetrology.lemma_S6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:29:11.5511+00:00
-- url     : https://prove2.me/theorems/e36859ab-6c8d-52bc-aa40-0f0a49bf23f3
-- title:
--   Lemma S6 (Inverse stability) — a unique nearby chart $\varphi$ with $\|\phi-\check\phi\| \le C\sqrt{\eta'}$, uniformly
-- statement:
--   Assume Appendix A (1)–(9) and fix a basis {H_i} of the traceless Hermitian r×r matrices. There are κ > 0, η > 0 and a constant C > 0 such that for every η′ < η and all (θ, U), (θ̌, Ǔ) ∈ Θ̄ × PU(r) with 1 − |⟨ψ_θ,U|ψ_θ̌,Ǔ⟩|² < η′: (1) there is a unique φ with (θ, φ) ∈ B_κ(ϕ̌), ϕ̌ = (θ̌, 0), and ψ_θ,U = ψ_θ,φ as rays (ψ_θ,φ the (C1) parameterization built on Ǔ); (2) ϕ = (θ, φ) satisfies ‖ϕ − ϕ̌‖ ≤ C √η′.
--
--   Differences from the source:
--   - encoding: ‖ϕ − ϕ̌‖ = O(√η′) → ∃ C > 0 (chosen before η′, θ, U, θ̌, Ǔ) with ‖ϕ − ϕ̌‖ ≤ C √η′; reason: the proof gives (C21) ε/10 ‖ϕ − ϕ̌‖² < η′, i.e. C = √(10/ε) with ε of Lemma S4, uniform in all states; the lemma is used uniformly in the End Matter
--   - reading: Lemma S6 states no domain for (θ, U), (θ̌, Ǔ) → θ, θ̌ ∈ Θ̄ (closure Θ) and U, Ǔ unitary (PU(r)); reason: the proof invokes Lemma S3, whose domain is Θ̄ × PU(r)
--   - reading: part 2: ϕ = (θ, φ) for the φ of part 1 → part 2 for every φ with (θ, φ) ∈ B_κ(ϕ̌) and ψθ,U = ψθ,φ; reason: by part 1 that φ is unique, so both readings coincide
--   - encoding: ψθ,U = ψθ,φ (states as rays in CP^{dr−1}) → PhaseEq (purU θ U) (purC Ǔ θ φ): equal up to a global phase; reason: Appendix C views states in CP^{dr−1}; unit vectors with the same ray differ by a phase
--   - encoding: Bκ(ϕ̌) = {ϕ | ‖ϕ − ϕ̌‖ < κ}, ϕ̌ = (θ̌, 0) → ‖joinParam θ φ − joinParam θ̌ 0‖ < κ in EuclideanSpace ℝ (Fin m ⊕ Fin (r²−1)); reason: the Euclidean norm of ℝ^{m+r²−1}
--   - reading: (9): ρθ "along with all regularity assumptions (except (1))" extends from Θ to Θ⋄ ⊇ Θ̄; (7), (8) uniform constants → AppendixA_Thm2: Θ open bounded; Θd open bounded with closure Θ ⊆ Θd; (2)–(6) and the uniform bounds (7) c ≤ λ_i and (8) a•1 ⪯ J(ρθ) ⪯ b•1 (a, b, c > 0) on Θd; reason: (9) says every regularity assumption except (1), so also (7) and (8), holds on Θ⋄; this is what makes the statements on Θ̄ meaningful
--   - encoding: U, Ǔ ∈ PU(r) = U(r)/U(1), d_PU(U, U0) = min_α ‖U − U0 e^{iα}‖ (‖·‖ = ‖·‖∞) → U : Matrix.unitaryGroup (Fin r) ℂ; dPU U U0 = ⨅ α : ℝ, ‖U − exp(iα) • U0‖ with the operator norm of toEuclideanCLM; equality in PU(r) = PhaseEq (equal up to a phase); reason: dPU and PhaseEq are invariant under phases, so they are functions on PU(r); the infimum over the circle is attained, so ⨅ is the min
--   - reading: ρθ ∈ ℝ^{d×d} (Appendix A (2)) → complex d×d density matrices ρ θ : Matrix (Fin d) (Fin d) ℂ with unit trace; reason: the paper treats ρθ as a quantum state with Hermitian (complex) operators throughout (Eqs. (4), (11)); the real case is included
--   - encoding: Appendix A (2) ρθ is C³ and (3) ρθ has rank r with distinct positive eigenvalues, (4) the C³ eigen-decomposition → SpectralOn: orthonormal e_i, ρ θ = Σ_i λ_i |e_i⟩⟨e_i|, λ_i > 0 for the r support indices (indices from 0: i < r), λ_i = 0 otherwise, distinct positive λ_i, λ_i and e_i C³ on the set; r ≤ d as a binder; reason: (2), the rank and positivity of (3) follow from (4) with C³ data and are not repeated; r ≤ d is implied by rank r and only types the support indices
-- source:
--   arXiv:2605.03975v3, Lemma S6, SM p. 5 (PDF 13)

import Mathlib
import Definitions.hex_ad.hex_ee.Def_PurifMetrology_Regularity
import Definitions.hex_32.hex_60.Def_PurifMetrology_paramC

namespace PurifMetrology

open Matrix

/-- **Lemma S6 (Inverse stability)** (arXiv:2605.03975v3, SM p. 5, PDF 13).  Under Appendix A
(1)–(9), for a fixed basis `{H_i}` of traceless Hermitian operators: there are `κ > 0`, `η > 0`
and a constant `C > 0` such that for every `η′ < η` and all `(θ, U), (θ̌, Ǔ) ∈ Θ̄ × PU(r)` with
`1 − |⟨ψ_{θ,U}|ψ_{θ̌,Ǔ}⟩|² < η′`:
1. there is a unique `φ` with `(θ, φ) ∈ B_κ(ϕ̌)`, `ϕ̌ = (θ̌, 0)`, and `ψ_{θ,U} = ψ_{θ,φ}` (rays);
2. `ϕ = (θ, φ)` satisfies `‖ϕ − ϕ̌‖ ≤ C √η′` (the paper's `O(√η′)`, uniformly). -/
theorem lemma_S6 {m d r : ℕ} (hrd : r ≤ d)
    (Θ Θd : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hA : AppendixA_Thm2 Θ Θd ρ r lam e)
    (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ) (hH : IsTracelessHermitianBasis H) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
      ∀ η' : ℝ, η' < η →
        ∀ θ ∈ closure Θ, ∀ θc ∈ closure Θ, ∀ U Uc : Matrix.unitaryGroup (Fin r) ℂ,
          infidelity (purU hrd lam e θ U) (purU hrd lam e θc Uc) < η' →
            (∃! φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1)),
              ‖joinParam θ φ - joinParam θc 0‖ < κ ∧
                PhaseEq (purU hrd lam e θ U) (purC hrd lam e H Uc θ φ)) ∧
            (∀ φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1)),
              ‖joinParam θ φ - joinParam θc 0‖ < κ →
                PhaseEq (purU hrd lam e θ U) (purC hrd lam e H Uc θ φ) →
                  ‖joinParam θ φ - joinParam θc 0‖ ≤ C * Real.sqrt η') := by sorry

end PurifMetrology
