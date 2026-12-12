-- Prove2me | Theorems.hex_e5.hex_d4.Thm_HighOrderDD_eq_26
-- name    : HighOrderDD.eq_26
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:25:46.19449+00:00
-- url     : https://prove2.me/theorems/e5d4c393-939e-58ad-9ce9-c11714e6fd54
-- title:
--   Eq. (26) (a $G$-labelled $\varepsilon$-consensus splitting of the densities $\tau^m$ gives $|M_{\alpha,m}|\le\varepsilon/(m+1)$)
-- statement:
--   In the setting of Theorem 1 ($H_{SB}=\sum_{\alpha\ne I}\sigma_\alpha\otimes B_\alpha$ with self-adjoint $B_\alpha$, $G$ a decoupling group for $H_0$ and $H_{SB}$), let $\varepsilon>0$, $K\ge0$, and let bins $A_g$, one for each $g\in G$ ($q=|G|$), form an $\varepsilon$-consensus splitting of $[0,1]$ for the densities $f_{m+1}(\tau)=\tau^m$, $m=0,\dots,K-1$ (so $F_{m+1}=1/(m+1)$). If $y_\alpha(\tau)=\gamma_\alpha(g)$ for $\tau\in A_g$ ($g^\dagger\sigma_\alpha g=\gamma_\alpha(g)\sigma_\alpha$), then for every Pauli string $\sigma_\alpha$ appearing in $H_{SB}$ and every $m<K$
--   $$|M_{\alpha,m}|=\Big|\int_0^1 y_\alpha(\tau)\tau^m\,d\tau\Big|\le\frac{\varepsilon}{m+1}.$$
--
--   Differences from the source:
--   - generalization: bins A_1, …, A_q made of the subintervals cut out by the cut points → any measurable, pairwise disjoint bins covering [0,1]; reason: the paper bins are an instance; (26) uses only the integrals over the bins
--   - encoding: bins labelled by g_c ∈ G, q = |G| → bins indexed by the elements of G (A : G → Set ℝ); reason: one bin per group element, as in the paper
--   - reading: Pauli strings σ_α (every α in H_SB) → non-identity strings with B_α ≠ 0; reason: as in Theorem 1; Σ_c γ_α(g_c) = 0 (S7) holds exactly for these
--   - generalization: H_0 = H_S ⊗ I_B + I_S ⊗ H_B with ‖H_0‖ = 1 → H_0 any operator commuting with every g ⊗ I_B; reason: the conclusion does not involve H_0
--   - encoding: y_α defined on the bins → a function y_α : ℝ → ℝ with y_α = γ_α(g) on A_g, values outside [0,1] free; reason: the bins cover [0,1], so y_α is determined on [0,1]
--   - generalization: K ≥ 1 (the cancellation order of Theorem 1) → any K ∈ ℕ; reason: K = 0 is an extra instance (no m < K, the conclusion is empty)
-- source:
--   Kim and Marvian, arXiv:2602.05343v2, End Matter, Eq. (26), p. 8

import Mathlib
import Definitions.hex_90.hex_38.Def_HighOrderDD_SystemBath
import Definitions.hex_a3.hex_56.Def_HighOrderDD_Switching
import Definitions.hex_28.hex_eb.Def_HighOrderDD_Consensus

set_option autoImplicit false

open Matrix QThermalClassical QThermalClassical.Supplement

namespace HighOrderDD

/-- **Eq. (26)** (arXiv:2602.05343v2, End Matter, p. 8). Let `G` be a decoupling group (Eq. (9)) for
`H_0` and `H_SB = Σ_α σ_α ⊗ B_α`, let `ε > 0`, and let bins `A_g`, labelled by `g ∈ G`
(`q = |G|`), form an `ε`-consensus splitting of `[0, 1]` for the densities `f_{m+1}(τ) = τ^m`, `m < K`. If `y_α` is the
switching function of this labelling, `y_α(τ) = γ_α(g)` for `τ ∈ A_g`, then
`|M_{α,m}| ≤ ε / (m + 1)` for every Pauli string `σ_α` appearing in `H_SB` and every `m < K`. -/
theorem eq_26 {n : ℕ} {HB : Type*} [NormedAddCommGroup HB] [InnerProductSpace ℂ HB]
    [CompleteSpace HB] (H0 : SBOp n HB) (B : PauliWord (Fin n) → (HB →L[ℂ] HB))
    (hB : ∀ s, IsSelfAdjoint (B s)) (G : Subgroup (Op (Fin n))ˣ)
    (hG : IsDecouplingGroup H0 (interaction B) G) (K : ℕ) (ε : ℝ) (hε : 0 < ε) (A : G → Set ℝ)
    (hA : IsConsensusSplitting ε (fun (j : Fin K) (τ : ℝ) => τ ^ (j : ℕ)) A)
    (y : PauliWord (Fin n) → ℝ → ℝ)
    (hy : ∀ s, ∀ g : G, ∀ τ ∈ A g,
      y s τ = conjSign (((g : G) : (Op (Fin n))ˣ) : Op (Fin n)) (pauliOp s)) :
    ∀ s : PauliWord (Fin n), Appears B s → ∀ m < K, |moment (y s) m| ≤ ε / (m + 1) := by sorry

end HighOrderDD
