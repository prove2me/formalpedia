-- Prove2me | Theorems.hex_e1.hex_00.Thm_AmortChanDiv_proposition_16
-- name    : AmortChanDiv.proposition_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:56.500477+00:00
-- url     : https://prove2.me/theorems/e100c73d-7ae5-51fa-8da3-2b8d5537bc30
-- title:
--   Proposition 16 — weak-converse bound on $\zeta_n$ by $D^{\mathcal A}$
-- statement:
--   For quantum channels $N,M$, $n\ge1$ and $\varepsilon\in[0,1)$: $\zeta_n(\varepsilon,N,M)\le\frac1{1-\varepsilon}(D^{\mathcal A}(N\|M)+\frac{h_2(\varepsilon)}n)$ (123); and for every Hamiltonian $H\ge0$ and $E\ge0$, $\zeta_n(\varepsilon,N,M,H,E)\le\frac1{1-\varepsilon}(D^{\mathcal A}_{H,E}(N\|M)+\frac{h_2(\varepsilon)}n)$ (124).
--
--   Differences from the source:
--   - reading: energy-constrained protocol of Section III F, (40)-(41), in ζ_n(ε,N,M,H,E) of (124) → zetaNHE with EnergyOK, the average energy constraint on the channel inputs under both hypotheses (ρ_{A_i} and τ_{A_i}); reason: (40) is written for ρ_{A_i}; (124) is proved through Lemma 15, whose proof (p. 22) uses that both reduced input states satisfy the constraint, as D^A_{H,E} (118) constrains both ρ_RA and σ_RA
--   - encoding: adaptive strategies {Q, A} of Section III.A with n uses → published RegChannelRenyi.AdaptiveStrategy a b n (memory ℂ^{dim i + 1} of any dimension, CPTP interleaving maps, common initial state, final test 0 ≤ Q ≤ I), uses indexed 0, …, n−1; reason: same strategies up to relabelling
--   - encoding: n ∈ ℕ (number of channel uses) → 1 ≤ n; reason: the quantities carry a factor 1/n; n counts uses
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: D(N(ρ)‖M(σ)) − D(ρ‖σ) in (52)/(118), undefined when both terms are +∞ → EReal subtraction (⊤ − ⊤ = ⊥): a pair with D(ρ‖σ) = +∞ never raises the supremum; reason: only excludes the undefined ∞ − ∞ terms
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Proposition 16, p. 23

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

/-- **Proposition 16** (p. 23). For `n ≥ 1` and `ε ∈ [0,1)`,
`ζ_n(ε,N,M) ≤ (1/(1−ε)) (D^A(N‖M) + h₂(ε)/n)` (123), and for energy-constrained protocols
(`H ≥ 0`, `E ≥ 0`) `ζ_n(ε,N,M,H,E) ≤ (1/(1−ε)) (D^A_{H,E}(N‖M) + h₂(ε)/n)` (124). -/
theorem proposition_16 [Nonempty a] (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) (n : ℕ) (hn : 1 ≤ n) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    zetaN ε n N M ≤ (((1 / (1 - ε) : ℝ)) : EReal) * (amortD relEntF N M + (((h2 ε / n : ℝ)) : EReal)) ∧
    ∀ (H : Matrix a a ℂ) (E : ℝ), H.PosSemidef → 0 ≤ E →
      zetaNHE ε n N M H E ≤
        (((1 / (1 - ε) : ℝ)) : EReal) * (amortDHE relEntF H E N M + (((h2 ε / n : ℝ)) : EReal)) := by sorry

end AmortChanDiv
