-- Prove2me | Theorems.hex_eb.hex_a8.Thm_AmortChanDiv_proposition_20
-- name    : AmortChanDiv.proposition_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:41.021611+00:00
-- url     : https://prove2.me/theorems/eba8070a-7e07-534b-bd3e-0026d945f108
-- title:
--   Proposition 20 — strong-converse lower bound on $H_n$
-- statement:
--   For quantum channels $N,M$, $r>0$ and $n\ge1$: $H_n(r,N,M)\ge\sup_{\alpha>1}\frac{\alpha-1}\alpha(r-\widetilde D^{\mathcal A}_\alpha(N\|M))\ge r-D_{\max}(N\|M)$ (141).
--
--   Differences from the source:
--   - encoding: adaptive strategies {Q, A} of Section III.A with n uses → published RegChannelRenyi.AdaptiveStrategy a b n (memory ℂ^{dim i + 1} of any dimension, CPTP interleaving maps, common initial state, final test 0 ≤ Q ≤ I), uses indexed 0, …, n−1; reason: same strategies up to relabelling
--   - encoding: n ∈ ℕ (number of channel uses) → 1 ≤ n; reason: the quantities carry a factor 1/n; n counts uses
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: D(N(ρ)‖M(σ)) − D(ρ‖σ) in (52)/(118), undefined when both terms are +∞ → EReal subtraction (⊤ − ⊤ = ⊥): a pair with D(ρ‖σ) = +∞ never raises the supremum; reason: only excludes the undefined ∞ − ∞ terms
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Proposition 20, p. 27

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences
import Definitions.hex_cd.hex_cc.Def_AmortChanDiv_Discrimination

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

namespace AmortChanDiv

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Proposition 20** (p. 27). For `r > 0` and `n ≥ 1`,
`H_n(r,N,M) ≥ sup_{α>1} ((α−1)/α)(r − D̃^A_α(N‖M)) ≥ r − D_max(N‖M)` (141). -/
theorem proposition_20 [Nonempty a] (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) (r : ℝ) (hr : 0 < r) (n : ℕ) (hn : 1 ≤ n) :
    (⨆ (α : ℝ) (_ : 1 < α), (((α - 1) / α : ℝ) : EReal) * ((r : EReal) - amortD (sandF α) N M))
        ≤ hanN r n N M ∧
    (r : EReal) - chanD dmaxF N M ≤
      ⨆ (α : ℝ) (_ : 1 < α), (((α - 1) / α : ℝ) : EReal) * ((r : EReal) - amortD (sandF α) N M) := by sorry

end AmortChanDiv
