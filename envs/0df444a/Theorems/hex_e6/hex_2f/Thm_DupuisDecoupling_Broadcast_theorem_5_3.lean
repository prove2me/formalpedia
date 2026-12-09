-- Prove2me | Theorems.hex_e6.hex_2f.Thm_DupuisDecoupling_Broadcast_theorem_5_3
-- name    : DupuisDecoupling.Broadcast.theorem_5_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:40.783152+00:00
-- url     : https://prove2.me/theorems/e62f9e6b-0c4a-51e7-9f0a-62047dcda4ec
-- title:
--   Theorem 5.3 — region (5.13) is achievable with rate-limited entanglement assistance, and the quantum Marton region with full assistance
-- statement:
--   Let $\mathcal N^{A'\to C_1C_2}$ be a quantum broadcast channel with Stinespring extension $U_{\mathcal N}^{A'\to C_1C_2E}$, let $\sigma^{A_1A_2A'D}$ be any pure state, and let $\rho^{A_1A_2C_1C_2ED}=U_{\mathcal N}\cdot\sigma$. Then:
--
--   1. every nonnegative rate four-tuple $(Q_1,Q_2,E_1,E_2)$ satisfying
--   $$0\le Q_1+E_1<H(A_1)_\rho,\quad Q_1-E_1<I(A_1\rangle C_1)_\rho,\quad 0\le Q_2+E_2<H(A_2)_\rho,\quad Q_2-E_2<I(A_2\rangle C_2)_\rho,\quad Q_1+E_1+Q_2+E_2<H(A_1A_2)_\rho\qquad(5.13)$$
--   is achievable for quantum transmission with rate-limited entanglement assistance through $\mathcal N$;
--
--   2. (fully entanglement-assisted coding, $E_1,E_2$ unconstrained) every nonnegative $(Q_1,Q_2)$ in the quantum Marton region
--   $$Q_1<\tfrac12I(A_1;C_1)_\rho,\quad Q_2<\tfrac12I(A_2;C_2)_\rho,\quad Q_1+Q_2<\tfrac12I(A_1;C_1)_\rho+\tfrac12I(A_2;C_2)_\rho-\tfrac12I(A_1;A_2)_\rho$$
--   is achievable together with some entanglement consumption rates $E_1,E_2$.
--
--   **Formalization Note** Achievability is that of §5.2 (vanishing unhalved trace-norm error, rates as exact limits of $\frac1n\log$ of dimensions, CPTP encoder and decoders). Both clauses are stated as printed; the time-sharing step of the printed proof is recorded as an open question in the moderation notes.
--
--   Differences from the source:
--   - encoding: complex finite-dimensional Hilbert spaces A, B, … (p. 6), pure states |ψ⟩, operators in L(A) → finite types with their computational bases; pure states as unit vectors of EuclideanSpace ℂ over the product of the system types; operators as complex matrices; tensor factors listed in a fixed (regrouped) order; reason: every finite-dimensional Hilbert space is isometric to ℂ^d; the trace norm and the entropies are invariant under the regrouping of tensor factors; same instances
--   - encoding: H(A)_ρ, H(A|B)_ρ, I(A;B)_ρ, I(A⟩B)_ρ with log base 2 (Defs 2.4–2.8, p. ix) → published QAlgorithms.vnEntropy (bits) and the local condEntropy, mutualInfo, coherentInfo built on it, evaluated on the reduced states (partial traces) of the pure state; reason: literal definitions; same values
--   - reading: encoders E_n^{M_{1,n}Ã_{1,n}→A′ⁿ} and decoders D_{i,n}^{C_iⁿB_{i,n}→M_{i,n}} of the achievability definition (p. 72) → BroadcastCode: a CPTP encoder on M₁Ã₁M₂Ã₂ → A′ⁿ and CPTP decoders C_iⁿB_i → M_i, with |M_i| = |R_i| = m_i ≥ 1 and |Ã_i| = |B_i| = e_i ≥ 1; reason: the printed superscript lists only Bob 1's systems, but the displayed error applies E_n to Φ^{R₁M₁}⊗Φ^{Ã₁B₁}⊗Φ^{R₂M₂}⊗Φ^{Ã₂B₂}, so it acts on both messages; the converse of Theorem 5.4 (Fannes, monotonicity of mutual information) needs CPTP codes, and with merely CP maps postselected teleportation would transmit at Q_i = E_i with no channel use
--   - encoding: Q_i = lim (1/n) log|M_{i,n}|, E_i = lim (1/n) log|Ã_{i,n}| and lim ‖…‖₁ = 0 (p. 72) → Tendsto (fun n => logb 2 m_i(n) / n) atTop (𝓝 Q_i), likewise E_i, and Tendsto of the unhalved trace-norm error to 0; the code sequence is indexed by every n ∈ ℕ (the n = 0 term does not affect a limit); reason: literal limits (not liminf), as printed; same instances
--   - encoding: N with Stinespring extension U_N^{A′→C₁C₂E}, pure σ^{A₁A₂A′D}, ρ = U_N · σ → an isometry U with IsStinespring N U, a unit vector σ, and outState U σ = ρ^{A₁A₂C₁C₂} (E and D traced out); reason: every quantity in (5.13) and the Marton region depends only on ρ^{A₁A₂C₁C₂}; a CPTP hypothesis on N is implied by the dilation; same instances
--   - reading: all rates satisfying (5.13); Marton rates Q₁, Q₂ → nonnegative Q₁, Q₂, E₁, E₂ (resp. Q₁, Q₂) satisfying the printed inequalities; reason: §5.2 (p. 72) defines the rates as limits of (1/n) log of dimensions ≥ 1, so the source's rates are nonnegative; the sign conditions only make this explicit (a tuple such as (−1, 0, 1, 0) can satisfy the inequalities of (5.13) but is not a rate tuple)
--   - reading: if we allow E₁ and E₂ to be maximized (fully entanglement-assisted coding), we get … Marton's region → for every nonnegative (Q₁, Q₂) in the Marton region there exist E₁, E₂ with (Q₁, Q₂, E₁, E₂) achievable; reason: fully entanglement-assisted coding places no limit on the entanglement consumption rates
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Theorem 5.3, p. 79

import Mathlib
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_29.hex_ca.Def_DupuisDecoupling_Broadcast_Entropies
import Definitions.hex_38.hex_6b.Def_DupuisDecoupling_Broadcast_Codes

noncomputable section

namespace DupuisDecoupling.Broadcast

open QAlgorithms

/-- **Theorem 5.3** (rate-limited entanglement-assisted broadcast coding and the quantum Marton
region), Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1,
pp. 79–80. Let `N^{A′→C₁C₂}` be a broadcast channel with Stinespring extension
`U_N^{A′→C₁C₂E}`, `σ^{A₁A₂A′D}` a pure state and `ρ = U_N · σ`. Then
(1) every nonnegative `(Q₁, Q₂, E₁, E₂)` in region (5.13) for `ρ` is achievable for quantum
transmission with rate-limited entanglement assistance through `N`; and
(2) (fully entanglement-assisted coding) every nonnegative `(Q₁, Q₂)` in the quantum Marton region
`Q₁ < ½I(A₁;C₁)_ρ`, `Q₂ < ½I(A₂;C₂)_ρ`, `Q₁ + Q₂ < ½I(A₁;C₁)_ρ + ½I(A₂;C₂)_ρ − ½I(A₁;A₂)_ρ`
is achievable together with some entanglement consumption rates `E₁, E₂`. -/
theorem theorem_5_3 {A1 A2 A' C1 C2 E D : Type}
    [Fintype A1] [DecidableEq A1] [Fintype A2] [DecidableEq A2] [Fintype A'] [DecidableEq A']
    [Fintype C1] [DecidableEq C1] [Fintype C2] [DecidableEq C2] [Fintype E] [DecidableEq E]
    [Fintype D] [DecidableEq D]
    (N : Superop A' (C1 × C2))
    (U : Matrix ((C1 × C2) × E) A' ℂ) (hU : IsStinespring N U)
    (σ : EuclideanSpace ℂ (((A1 × A2) × A') × D)) (hσ : ‖σ‖ = 1) :
    region513 (outState U σ) ⊆ capacityRegion N ∧
      ∀ q ∈ martonRegion (outState U σ), ∃ E1 E2 : ℝ, IsAchievable N q.1 q.2 E1 E2 := by sorry

end DupuisDecoupling.Broadcast

end
