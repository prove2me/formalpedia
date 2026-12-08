-- Prove2me | Theorems.hex_f2.hex_31.Thm_AmortChanDiv_proposition_41
-- name    : AmortChanDiv.proposition_41
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:37.308198+00:00
-- url     : https://prove2.me/theorems/f231561f-6cc4-5bd7-a2b7-d38e00f02042
-- title:
--   Proposition 41 — amortization collapse of $\widetilde D_\alpha$ ($\alpha>1$) against a replacer channel
-- statement:
--   For every quantum channel $N:A\to B$, every replacer channel $R(\cdot)=\operatorname{Tr}(\cdot)\tau_B$ and every $\alpha>1$: $\widetilde D^{\mathcal A}_\alpha(N\|R)=\widetilde D_\alpha(N\|R)$ (283).
--
--   Differences from the source:
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: D(N(ρ)‖M(σ)) − D(ρ‖σ) in (52)/(118), undefined when both terms are +∞ → EReal subtraction (⊤ − ⊤ = ⊥): a pair with D(ρ‖σ) = +∞ never raises the supremum; reason: only excludes the undefined ∞ − ∞ terms
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Proposition 41, p. 45

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

namespace AmortChanDiv

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Proposition 41** (p. 45). For every channel `N`, every replacer channel `R(·) = Tr(·) τ_B`
and every `α > 1`, `D̃^A_α(N‖R) = D̃_α(N‖R)` (283). -/
theorem proposition_41 [Nonempty a] (N : MatrixMap a b ℂ) (hN : IsCPTP N) (τ : Matrix b b ℂ) (hτ : IsDensity τ) (α : ℝ) (hα : 1 < α) :
    amortD (sandF α) N (replacer τ) = chanD (sandF α) N (replacer τ) := by sorry

end AmortChanDiv
