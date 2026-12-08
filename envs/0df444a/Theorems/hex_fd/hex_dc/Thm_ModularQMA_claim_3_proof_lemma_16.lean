-- Prove2me | Theorems.hex_fd.hex_dc.Thm_ModularQMA_claim_3_proof_lemma_16
-- name    : ModularQMA.claim_3_proof_lemma_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:23.593205+00:00
-- url     : https://prove2.me/theorems/fddca758-c3ee-5c9c-a978-f9852f96e219
-- title:
--   Claim (3) in the proof of Lemma 16: σ^{(0,0)}_Z ≈_{c,poly(δ)} σ^{(1,0)}_Z (corrected: + negl(λ))
-- statement:
--   There are constants $C,c>0$ such that in the setting of Lemma 16 there are subnormalized states $\sigma^{(\theta,x)}_Z$ with $\rho^{(0)}\approx_{\mathrm{poly}(\delta)}\sigma^{(0,0)}\otimes|0\rangle\langle0|_B\otimes|0\rangle\langle0|_X+\sigma^{(0,1)}\otimes|1\rangle\langle1|_B\otimes|1\rangle\langle1|_X$ and $\rho^{(1)}\approx_{\mathrm{poly}(\delta)}\sigma^{(1,0)}\otimes|+\rangle\langle+|_B\otimes|0\rangle\langle0|_X+\sigma^{(1,1)}\otimes|-\rangle\langle-|_B\otimes|1\rangle\langle1|_X$ (symmetric trace distance $\le C\delta^c$) and $\\sigma^{(0,0)}_Z \\approx_{c,\\mathrm{poly}(\\delta)} \\sigma^{(1,0)}_Z$ (every QPT distinguisher has advantage $\le C\delta^c+\mathrm{negl}(\lambda)$).
--
--   Differences from the source:
--   - correction: ≈_{c,poly(δ)}: advantage poly(δ) → advantage ≤ C·δ^c + negl(λ) for absolute constants C, c > 0 (chosen first); reason: the hypothesis Tr_X ρ⁽⁰⁾ ≈c Tr_X ρ⁽¹⁾ gives only negligible, not zero, advantage; at δ = 0 the printed bound would demand perfect indistinguishability (e.g. ρ⁽⁰⁾, ρ⁽¹⁾ ideal CHSH states with Z holding a negligibly biased bit that is perfectly correlated with θ)
--   - reading: the states σ^{(θ,x)}_Z constructed in the proof → there exist subnormalized σ^{(θ,x)}_Z satisfying the proof's two trace-distance approximations (≤ C·δ^c in the symmetric trace distance) and the claim; reason: the approximations determine the σ's up to poly(δ)
--   - encoding: states ρ⁽⁰⁾, ρ⁽¹⁾ and δ → families indexed by λ with δ(λ) ≥ 0; X is the last qubit and is classical (block diagonal); reason: computational indistinguishability is asymptotic
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, Claim (3) (proof of Lemma 16), p. 15

import Mathlib
import Definitions.hex_4b.hex_d5.Def_ModularQMA_CHSH

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem PolyTimeComputable)

namespace ModularQMA

/-- **Claim (3)** (proof of Lemma 16, p. 15). There are constants `C, c > 0` such that in the
setting of Lemma 16 there are subnormalized states `σ^{(θ,x)}_Z` with
`ρ⁽⁰⁾ ≈_{poly(δ)} σ^{(0,0)} ⊗ |0⟩⟨0|_B ⊗ |0⟩⟨0|_X + σ^{(0,1)} ⊗ |1⟩⟨1|_B ⊗ |1⟩⟨1|_X` and
`ρ⁽¹⁾ ≈_{poly(δ)} σ^{(1,0)} ⊗ |+⟩⟨+|_B ⊗ |0⟩⟨0|_X + σ^{(1,1)} ⊗ |−⟩⟨−|_B ⊗ |1⟩⟨1|_X` (trace distance
`≤ C·δ^c`) and `σ^{(0,0)}_Z ≈_{c,poly(δ)} σ^{(1,0)}_Z`. -/
theorem claim_3_proof_lemma_16 : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (nZ : ℕ → ℕ) (ρ0 ρ1 : (lam : ℕ) → Matrix (Basis (nZ lam + 2)) (Basis (nZ lam + 2)) ℂ)
      (δ : ℕ → ℝ), L16Setting nZ ρ0 ρ1 δ →
      ∃ σ : Bool → Bool → (lam : ℕ) → Matrix (Basis (nZ lam)) (Basis (nZ lam)) ℂ,
        ZDecomp C c nZ ρ0 ρ1 δ σ ∧ CompIndistPolyWith (k := nZ) C c (σ false false) (σ true false) δ := by sorry

end ModularQMA
