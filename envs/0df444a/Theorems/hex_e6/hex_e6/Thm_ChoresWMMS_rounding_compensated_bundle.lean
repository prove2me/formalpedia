-- Prove2me | Theorems.hex_e6.hex_e6.Thm_ChoresWMMS_rounding_compensated_bundle
-- name    : ChoresWMMS.rounding_compensated_bundle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:30:17.213026+00:00
-- url     : https://prove2.me/theorems/e6e640e9-201a-5bac-9648-400d3edbb765
-- title:
--   Step $I_3\to I_4$: $v'_i(B^i_j\cup M^4_{i,j})=v_i(B^i_j)$
-- statement:
--   This is the displayed identity of the step $I_3\to I_4$ in the proof of Theorem 1 (Appendix A.1, p. 28):
--
--   $$
--   v'_i\bigl(B^i_j\cup M^4_{i,j}\bigr)=v'_i(B^i_j)+\sum_{t=1}^{l}\frac{w_1}{2^{q_t}}=v_i(B^i_j).
--   $$
--
--   Let $I=(N,M,w,v)$ be an instance, and let $w_1$ be its largest weight. For each agent $a_l$, let $B^l=(B^l_1,\dots,B^l_n)$ be a partition of $M$. For each pair $(l,j)$, let $q_1,\dots,q_{l_{lj}}$ be positive integers that satisfy
--   $$v_l(B^l_j)-v'_l(B^l_j)=\sum_t \frac{w_1}{2^{q_t}},$$
--   where $v'_l(e)$ is $v_l(e)$ rounded down to a power-of-$\tfrac12$ multiple of $w_1$. The instance $I_4$ has the rounded costs on $M$. It also has compensating items $M^4_{l,j}=\{e^{l,j}_1,\dots\}$, with $v'_l(e^{l,j}_t)=w_1/2^{q_t}$ for agent $a_l$ and cost $0$ for every other agent.
--
--   Fix an agent $a_i$, and let $C$ be any partition of $M\cup M^4$ that places each original item into its bundle of $B^i$ and places $M^4_{i,j}$ into bundle $j$. Items of $M^4_{l,j}$ with $l\ne i$ may be placed arbitrarily. Then for every $j$:
--
--   1. $v'_i(C_j)=v'_i(B^i_j)+\sum_t w_1/2^{q_t}$;
--   2. $v'_i(C_j)=v_i(B^i_j)$.
--
--   So the compensated partition has, for $a_i$, the same bundle costs in $I_4$ as $B^i$ has in $I_3$. This is why it witnesses the same weighted maximin share after rounding.
--
--   **Formalization Note** $I_4$ is `roundValues I qs`, the compensation data is `IsRoundingCompensation I B qs`, and $e^{l,j}_t$ is `Sum.inr ⟨(l, j), t⟩`. The partitions $B$ need not be WMMS-defining for this identity.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.1, step I3 -> I4, p. 28: 'v'_i(B^i_j ∪ M4_{i,j}) = v'_i(B^i_j) + sum_{t=1}^l w_1/2^{q_t} = v_i(B^i_j) = w_j'; compensating items created for other agents can be distributed arbitrarily.

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

namespace ChoresWMMS

open Finset

theorem rounding_compensated_bundle {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (B : N → M → N) (qs : N → N → List ℕ)
    (hqs : IsRoundingCompensation I B qs) (i : N) (C : RoundedItems N M qs → N)
    (hC1 : ∀ e, C (Sum.inl e) = B i e)
    (hC2 : ∀ j (t : Fin (qs i j).length), C (Sum.inr ⟨(i, j), t⟩) = j) (j : N) :
    (roundValues I qs).cost i (bundle C j) =
      ∑ e ∈ bundle (B i) j, roundDownCost (wmax I) (I.v i e) +
        ((qs i j).map fun q => wmax I / (2 : ℝ) ^ q).sum ∧
    (roundValues I qs).cost i (bundle C j) = I.cost i (bundle (B i) j) := by sorry

end ChoresWMMS
