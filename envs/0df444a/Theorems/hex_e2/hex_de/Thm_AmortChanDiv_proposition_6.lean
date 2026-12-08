-- Prove2me | Theorems.hex_e2.hex_de.Thm_AmortChanDiv_proposition_6
-- name    : AmortChanDiv.proposition_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:22.009174+00:00
-- url     : https://prove2.me/theorems/e2de42b4-4a0a-5c63-9f03-acb1f529802f
-- title:
--   Proposition 6 — data processing of $\mathbf D^{\mathcal A}$ under superchannels
-- statement:
--   For every generalized divergence, quantum channels $N,M:A\to B$, a finite memory $E$ and CPTP maps $\Lambda_{C\to AE}$, $\Omega_{BE\to D}$, with $\Theta[\Psi]=\Omega\circ(\Psi\otimes I_E)\circ\Lambda$: $\mathbf D^{\mathcal A}(\Theta(N)\|\Theta(M))\le\mathbf D^{\mathcal A}(N\|M)$ (63).
--
--   Differences from the source:
--   - reading: a superchannel Θ : L(A→B) → L(C→D) (any linear supermap preserving channels) → superApply Λ Ω, the physical realization (4) with finite E and CPTP Λ, Ω; reason: the paper defines superchannels through (4) via [28], and its proof uses only this form
--   - encoding: generalized divergence D : S(A)×S(A) → ℝ∪{+∞} obeying data processing (45) for arbitrary systems and channels → D : DivFamily (a function on every finite system) with IsGenDiv D: never −∞ on states and data processing under every CPTP map between finite systems; reason: same objects; values off states are never used
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: D(N(ρ)‖M(σ)) − D(ρ‖σ) in (52)/(118), undefined when both terms are +∞ → EReal subtraction (⊤ − ⊤ = ⊥): a pair with D(ρ‖σ) = +∞ never raises the supremum; reason: only excludes the undefined ∞ − ∞ terms
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Proposition 6, p. 15

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

namespace AmortChanDiv

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Proposition 6** (Data processing, p. 15). For every superchannel in its realized form (4),
`Θ[Ψ] = Ω_{BE→D} ∘ (Ψ ⊗ I_E) ∘ Λ_{C→AE}`, `D^A(Θ(N)‖Θ(M)) ≤ D^A(N‖M)` (63). -/
theorem proposition_6 [Nonempty a] {c d e : Type} [Fintype c] [DecidableEq c] [Fintype d]
    [DecidableEq d] [Fintype e] [DecidableEq e] (D : DivFamily) (hD : IsGenDiv D)
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) (Λ : MatrixMap c (a × e) ℂ) (Ω : MatrixMap (b × e) d ℂ)
    (hΛ : IsCPTP Λ) (hΩ : IsCPTP Ω) :
    amortD D (superApply Λ Ω N) (superApply Λ Ω M) ≤ amortD D N M := by sorry

end AmortChanDiv
