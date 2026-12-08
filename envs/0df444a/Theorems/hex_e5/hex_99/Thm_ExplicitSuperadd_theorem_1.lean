-- Prove2me | Theorems.hex_e5.hex_99.Thm_ExplicitSuperadd_theorem_1
-- name    : ExplicitSuperadd.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:29.855007+00:00
-- url     : https://prove2.me/theorems/e599238a-de29-57e1-a43c-21f4c0cb634d
-- title:
--   Theorem 1: channels $\Phi_N$ with $k\le e^{aN}$, $n\le e^{e^{aN}}$, $\chi_{\max}(\Phi_N^{\otimes2})>N$, $\chi_{\max}(\Phi_N)<1/N$; unbounded gap $C(\Phi)-\chi_{\max}(\Phi)$
-- statement:
--   For each $N\ge1$, there exists an explicit quantum channel $\Phi_N:M_n\to M_k$ with output dimension $k$ exponential in $N$ and input dimension $n$ doubly exponential in $N$, such that
--
--   $$\chi_{\max}(\Phi_N^{\otimes2})>N,\qquad\chi_{\max}(\Phi_N)<\frac1N.\qquad(2)$$
--
--   In particular, the gap between $C(\Phi)$ and $\chi_{\max}(\Phi)$ can be unbounded.
--
--   Formally: there is a constant $a>0$ such that for every integer $N\ge1$ there are $n,k$ and a quantum channel $\Phi_N:M_n\to M_k$ with $k\le e^{aN}$, $n\le e^{e^{aN}}$, $\chi_{\max}(\Phi_N\otimes\Phi_N)>N$ and $\chi_{\max}(\Phi_N)<1/N$; and for every $B\in\mathbb R$ there is a quantum channel $\Phi$ whose classical capacity $C(\Phi)=\lim_m\frac1m\chi_{\max}(\Phi^{\otimes m})$ (Eq. (1)) exists and satisfies $C(\Phi)-\chi_{\max}(\Phi)>B$. Here $\chi_{\max}$ is the one-shot Holevo information $\sup\,[H(\sum_xp_x\Phi(\rho_x))-\sum_xp_xH(\Phi(\rho_x))]$ over finite ensembles, in nats.
--
--   Differences from the source:
--   - reading: "k exponential in N and n doubly exponential in N" → ∃ a > 0 (chosen before N) with k ≤ e^{aN} and n ≤ e^{e^{aN}} for every N ≥ 1; reason: the intro (question 3) asks which dimension bounds suffice, so upper bounds; a lower bound k > e^{N/2} is automatic from χmax(Φ ⊗ Φ) ≤ 2 log k
--   - reading: "an explicit quantum channel" → an existentially quantified quantum channel; reason: explicitness is not expressible by ∃; the explicit construction is carried by the milestones (Proposition 3, Corollary 2, Eqs. (66)-(68)) and the circuit goal
--   - reading: χmax(Φ), "the optimal asymptotic rate achievable with product-state codewords" [1, 2] → the Holevo formula sup over finite ensembles of H(∑ p_x Φ(ρ_x)) − ∑ p_x H(Φ(ρ_x)), natural logarithm; reason: Holevo–Schumacher–Westmoreland theorem [1, 2]; "logarithms are natural" (p. 2)
--   - reading: "In particular, the gap between C(Φ) and χmax(Φ) can be unbounded", C(Φ) = lim (1/n) χmax(Φ^{⊗n}) (1) → ∀ B, ∃ a channel Φ and C with (1/m) χmax(Φ^{⊗m}) → C and C − χmax(Φ) > B; reason: the limit in (1) is asserted to exist rather than read through a junk value
--   - encoding: quantum channel Φ_N : M_n → M_k; Φ_N^{⊗2} on entangled inputs → a map on Fin n × Fin n matrices with a Kraus representation ∑ K_i X K_i†, ∑ K_i† K_i = I; Φ ⊗ Φ = QFairEx.kronMap Φ Φ (matrix units); reason: standard characterization of CPTP maps; kronMap is the tensor product of linear maps
-- source:
--   H.-C. Cheng, B. Lovitz and P. Wu, arXiv:2609.26743v2, Theorem 1, p. 1 (PDF 1)

import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_c8.hex_93.Def_ExplicitSuperadd_Channels

set_option autoImplicit false

namespace ExplicitSuperadd

open Matrix

/-- Theorem 1, arXiv:2609.26743v2, p. 1. There is a constant `a > 0` such that for each `N ≥ 1`
there is a quantum channel `Φ_N : M_n → M_k` with output dimension `k ≤ e^{aN}` (exponential in `N`)
and input dimension `n ≤ e^{e^{aN}}` (doubly exponential in `N`) such that
`χmax(Φ_N^{⊗2}) > N` and `χmax(Φ_N) < 1/N` (2). In particular, the gap between `C(Φ)` and `χmax(Φ)`
can be unbounded: for every `B` there is a channel `Φ` whose classical capacity
`C(Φ) = lim_m (1/m) χmax(Φ^{⊗m})` (1) exists and satisfies `C(Φ) − χmax(Φ) > B`.
All entropies and Holevo quantities are in nats. -/
theorem theorem_1 :
    (∃ a : ℝ, 0 < a ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ (n k : ℕ) (Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin k) (Fin k) ℂ),
        IsChannel Φ ∧ (k : ℝ) ≤ Real.exp (a * N) ∧ (n : ℝ) ≤ Real.exp (Real.exp (a * N)) ∧
        (N : ℝ) < chiMax (QFairEx.kronMap Φ Φ) ∧ chiMax Φ < 1 / (N : ℝ)) ∧
    (∀ B : ℝ, ∃ (n k : ℕ) (Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin k) (Fin k) ℂ),
      IsChannel Φ ∧ ∃ C : ℝ, IsClassicalCapacity Φ C ∧ B < C - chiMax Φ) := by sorry

end ExplicitSuperadd
