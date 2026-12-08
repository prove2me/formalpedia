-- Prove2me | Theorems.hex_dd.hex_9d.Thm_AmortChanDiv_lemma_38
-- name    : AmortChanDiv.lemma_38
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:36.885662+00:00
-- url     : https://prove2.me/theorems/dd9d78ee-e1f1-57e6-abd6-2d3f1085c91e
-- title:
--   Lemma 38 — amortization collapse of the energy-constrained relative entropy against a replacer channel
-- statement:
--   For a quantum channel $N:A\to B$, a replacer channel $R(\cdot)=\operatorname{Tr}(\cdot)\tau_B$, a Hamiltonian $H_A\ge0$ and $E\ge0$: $D^{\mathcal A}_{H,E}(N\|R)=D_{H,E}(N\|R)=\sup_{\psi_{RA}:\operatorname{Tr}[H_A\psi_A]\le E}D(N(\psi_{RA})\|R(\psi_{RA}))$ (272).
--
--   Differences from the source:
--   - reading: sup over ψ_RA in (272) → pure ψ_RA with R ≅ A (unit vectors on A × A); reason: (117) defines D_{H,E} this way: "it suffices to optimize over pure states with system R isomorphic to system A"
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: D(N(ρ)‖M(σ)) − D(ρ‖σ) in (52)/(118), undefined when both terms are +∞ → EReal subtraction (⊤ − ⊤ = ⊥): a pair with D(ρ‖σ) = +∞ never raises the supremum; reason: only excludes the undefined ∞ − ∞ terms
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Lemma 38, p. 43

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

namespace AmortChanDiv

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Lemma 38** (p. 43). For a channel `N`, a replacer channel `R(·) = Tr(·) τ_B`, a Hamiltonian
`H_A ≥ 0` and `E ≥ 0`: `D^A_{H,E}(N‖R) = D_{H,E}(N‖R)` (272), the latter the supremum over pure
`ψ_RA` (`R ≅ A`) with `Tr[H_A ψ_A] ≤ E` of `D(N(ψ_RA)‖R(ψ_RA))`. -/
theorem lemma_38 [Nonempty a] (N : MatrixMap a b ℂ) (hN : IsCPTP N) (τ : Matrix b b ℂ) (hτ : IsDensity τ)
    (H : Matrix a a ℂ) (hH : H.PosSemidef) (E : ℝ) (hE : 0 ≤ E) :
    amortDHE relEntF H E N (replacer τ) = chanDHE relEntF H E N (replacer τ) := by sorry

end AmortChanDiv
