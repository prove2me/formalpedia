-- Prove2me | Theorems.hex_ec.hex_3f.Thm_ModularQMA_lemma_16
-- name    : ModularQMA.lemma_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:22.778793+00:00
-- url     : https://prove2.me/theorems/ec3fcab8-51d1-5877-8070-d564fe0f7cb1
-- title:
--   Lemma 16: computational CHSH rigidity (corrected: ≈_{c,poly(δ)} with + negl(λ))
-- statement:
--   There are constants $C,c>0$ such that for all families of states $\rho^{(0)}_{Z,B,X},\rho^{(1)}_{Z,B,X}$ ($X$ classical, $Z$ of any size, $B$ one qubit) with $\mathrm{Tr}_X\rho^{(0)}\approx_c\mathrm{Tr}_X\rho^{(1)}$ and $\frac14\mathrm{Tr}(\Pi^{(0,0)}\rho^{(0)})+\frac14\mathrm{Tr}(\Pi^{(0,1)}\rho^{(0)})+\frac14\mathrm{Tr}(\Pi^{(1,0)}\rho^{(1)})+\frac14\mathrm{Tr}(\Pi^{(1,1)}\rho^{(1)})\ge\cos^2(\pi/8)-\delta$, there is a state $\sigma_Z$ with $\frac12\rho^{(0)}\otimes|0\rangle\langle0|_T+\frac12\rho^{(1)}\otimes|1\rangle\langle1|_T\approx_{c,\mathrm{poly}(\delta)}\sigma_Z\otimes\frac14\sum_{x,\theta}(H^\theta|x\rangle\langle x|H^\theta)_B\otimes|x\rangle\langle x|_X\otimes|\theta\rangle\langle\theta|_T$: every QPT distinguisher has advantage $\le C\delta^c+\mathrm{negl}(\lambda)$.
--
--   Differences from the source:
--   - correction: ≈_{c,poly(δ)}: advantage poly(δ) → advantage ≤ C·δ^c + negl(λ) for absolute constants C, c > 0 (chosen first); reason: the hypothesis Tr_X ρ⁽⁰⁾ ≈c Tr_X ρ⁽¹⁾ gives only negligible, not zero, advantage; at δ = 0 the printed bound would demand perfect indistinguishability (e.g. ρ⁽⁰⁾, ρ⁽¹⁾ ideal CHSH states with Z holding a negligibly biased bit that is perfectly correlated with θ)
--   - reading: there exists σ_Z → there exists a density matrix σ_Z (normalized); reason: both sides of the relation are states; the proof's σ^{(0,0)} is normalized by its weight 1/2
--   - encoding: states ρ⁽⁰⁾, ρ⁽¹⁾ and δ → families indexed by λ with δ(λ) ≥ 0; X is the last qubit and is classical (block diagonal); reason: computational indistinguishability is asymptotic
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, Lemma 16, p. 14

import Mathlib
import Definitions.hex_4b.hex_d5.Def_ModularQMA_CHSH

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem PolyTimeComputable)

namespace ModularQMA

/-- **Lemma 16** (pp. 14–15). There are constants `C, c > 0` such that for all states
`ρ⁽⁰⁾_{Z,B,X}, ρ⁽¹⁾_{Z,B,X}` (`X` classical, `Z` of any size, `B` one qubit) with
`Tr_X ρ⁽⁰⁾ ≈c Tr_X ρ⁽¹⁾` and CHSH score `≥ cos²(π/8) − δ`, there is a state `σ_Z` with
`½ρ⁽⁰⁾ ⊗ |0⟩⟨0|_T + ½ρ⁽¹⁾ ⊗ |1⟩⟨1|_T ≈_{c,poly(δ)} σ_Z ⊗ ¼ Σ_{x,θ} (H^θ|x⟩⟨x|H^θ)_B ⊗ |x⟩⟨x|_X ⊗
|θ⟩⟨θ|_T` (advantage `≤ C·δ^c + negl(λ)` for every QPT distinguisher). -/
theorem lemma_16 : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (nZ : ℕ → ℕ) (ρ0 ρ1 : (lam : ℕ) → Matrix (Basis (nZ lam + 2)) (Basis (nZ lam + 2)) ℂ)
      (δ : ℕ → ℝ), L16Setting nZ ρ0 ρ1 δ →
      ∃ σ : (lam : ℕ) → Matrix (Basis (nZ lam)) (Basis (nZ lam)) ℂ, (∀ lam, IsDensity (σ lam)) ∧
        CompIndistPolyWith (k := fun lam => nZ lam + 2 + 1) C c
          (fun lam => l16Left (ρ0 lam) (ρ1 lam)) (fun lam => l16Right (σ lam)) δ := by sorry

end ModularQMA
