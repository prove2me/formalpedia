-- Prove2me | Theorems.hex_dd.hex_14.Thm_RiskBasedADL_minimax_leverage_sybil_resistant
-- name    : RiskBasedADL.minimax_leverage_sybil_resistant
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:10.580943+00:00
-- url     : https://prove2.me/theorems/dd145e8d-30bb-5191-a0c4-fc51d691b00f
-- title:
--   Theorem 2.9 — the minimax leverage policy is Sybil resistant
-- statement:
--   Fix:
--   - non-attacker accounts $(q_j,E_j)_{j\in N}$ with $q_j\ge0$ and $E_j>0$ ($N$ finite, possibly empty);
--   - an attacker aggregate $(q_A,E_A)$ with $q_A\ge0$ and $E_A>0$;
--   - $K\ge1$ and a Sybil split $\{(q_k,E_k)\}_{k=1}^K\in(\mathbb R_+\times\mathbb R_{++})^K$ with $\sum_kq_k=q_A$ and $\sum_kE_k=E_A$;
--   - $Q$ with $0<Q<\sum_{j\in N}q_j+q_A$, and a price $p_\tau>0$.
--
--   Then the attacker's total water-filling buyback in the split economy $N\cup\{1,\dots,K\}$ is at least her water-filling buyback in the unsplit economy $N\cup\{A\}$.
--
--   Differences from the source:
--   - encoding: index sets I_K = N ∪ A_K, the minimax leverage allocation of each economy → N ⊕ Fin K and N ⊕ Unit, allocation wfAlloc (threshold inf{t ≥ 0 : G(t) ≤ Q}); reason: for 0 < Q < total position the threshold is the unique root of the economy's equation (8), as in the proof on p. 45
--   - generalization: non-attacker short accounts with positions qⱼ > 0 (Section 2 standing condition, p. 7) → qⱼ ≥ 0, and N any finite index set, possibly empty; reason: the instances with every qⱼ > 0 and N nonempty are exactly the source's; the subadditivity proof on p. 45 never uses qⱼ > 0
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Theorem 2.9, p. 13

import Mathlib
import Definitions.hex_42.hex_49.Def_RiskBasedADL_WaterFilling

namespace RiskBasedADL

/-- **Theorem 2.9** (arXiv:2603.15963v2, Theorem 2.9, p. 13, with Definitions 2.7–2.8). The minimax leverage
policy is Sybil resistant: for every set `N` of non-attacker accounts `(qⱼ, Eⱼ)` with `qⱼ ≥ 0`,
`Eⱼ > 0`, every attacker aggregate `(q_A, E_A) ∈ ℝ₊ × ℝ₊₊`, every `K ≥ 1` and every Sybil split
`{(q_k, E_k)}_{k=1}^K` of `(q_A, E_A)`, and every `Q` with `0 < Q < ∑_N qⱼ + q_A`, the attacker's
total water-filling buyback in the split economy `N ∪ A_K` is at least her buyback `X¹_A` in the
unsplit economy `N ∪ A_1`.

**Formalization Note** The unsplit economy is indexed by `N ⊕ Unit`, the split one by
`N ⊕ Fin K`; in each, the allocation is the water-filling rule of that economy with the same `Q`
and `pτ > 0` (`wfAlloc`, the unique root of its own equation (8)). -/
theorem minimax_leverage_sybil_resistant {N : Type*} [Fintype N] (pτ : ℝ) (hpτ : 0 < pτ)
    (qN EN : N → ℝ) (hqN : ∀ j, 0 ≤ qN j) (hEN : ∀ j, 0 < EN j)
    (qA EA : ℝ) (hqA : 0 ≤ qA) (hEA : 0 < EA)
    (K : ℕ) (hK : 0 < K) (qk Ek : Fin K → ℝ) (hsplit : IsSybilSplit qA EA qk Ek)
    (Q : ℝ) (hQ : 0 < Q) (hQ' : Q < ∑ j, qN j + qA) :
    wfAlloc pτ (Sum.elim qN fun _ : Unit => qA) (Sum.elim EN fun _ : Unit => EA) Q (Sum.inr ()) ≤
      ∑ k, wfAlloc pτ (Sum.elim qN qk) (Sum.elim EN Ek) Q (Sum.inr k) := by sorry

end RiskBasedADL
