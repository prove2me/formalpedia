-- Prove2me | Theorems.hex_fc.hex_d5.Thm_ConstTimeSurgeryHGP_Faithfulness_near_linear_ancilla_bound
-- name    : ConstTimeSurgeryHGP.Faithfulness.near_linear_ancilla_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-14T22:13:16.113678+00:00
-- url     : https://prove2.me/theorems/fcd5aef5-da52-5023-9b33-10540c6e1350
-- title:
--   Theorem 1, near-linear ancilla bound (eqs. (70)-(71), corrected supported form)
-- statement:
--   For every $\Delta,a\in\mathbb N$ there are natural constants $w,K'$, chosen before the codes, measured operators, surgery count, and distance, with the following property. Let $C_\bullet,D_\bullet$ be two-term based complexes with $\Delta$-sparse $\partial_C$, and put $n=\dim(C\otimes D)_1$. Suppose
--
--   $$(\dim C_1)^2\le a^2n,\qquad(\dim D_1)^2\le a^2n.$$
--
--   Let $c_1,\dots,c_t\in\ker\partial_{C,1}$ be linearly independent and supported in the corrected sense: for every $i$, each check meets $\operatorname{supp}(c_i)$ in at most two bits, or $D_1=0$. Then for every $d\le d_1(C\otimes D),d^1(C\otimes D)$ there exist gadgets $g[i]:G[i]_\bullet\to C_\bullet$ satisfying conditions 1--4 with sparsity $w$, whose lifts satisfy fast surgery conditions 1--3 and whose ancilla counts obey
--
--   $$\dim(G[i]\otimes D)_0\le K'n(\lfloor\log_2n\rfloor+1)^3$$
--
--   for every $i$.
--
--   Differences from the source:
--   - correction: Theorem 1 claims fast surgery for arbitrary measured cycles → Lean uses the supported-family premise, with the $D_1=0$ branch retained; reason: without it the $K_4$ gadget refutes fast surgery condition 3
--   - encoding: the source writes $O(\sqrt n)$ and $O(n\log^3n)$ → Lean fixes $a$ first, chooses $K'$ after only $\Delta,a$, writes the square bounds without real square roots, and uses $(\operatorname{Nat.log}_2n+1)^3$; reason: this makes every asymptotic constant and the $n=0,1$ boundary explicit
--   - generalization: the source discusses $[[n,O(n),\sqrt n]]$ HGP codes → Lean needs only the two displayed factor-length bounds and the actual distance inequalities for an arbitrary $d$; reason: the rate and $\sqrt n$ distance scaling are not used in the ancilla-count derivation, and every source instance satisfies the Lean premises after choosing $a$
-- source:
--   arXiv:2603.02157v1, Theorem 1, eqs. (70)-(71), p. 14

import Mathlib
import Definitions.hex_b6.hex_85.Def_ConstTimeSurgeryHGP_Gadget

namespace ConstTimeSurgeryHGP.Faithfulness

open BasedComplex

/-- The supported-family form of the near-linear ancilla estimate (70)--(71)
(arXiv:2603.02157v1, p. 14).  Put `n = dim (C ⊗ D)₁`.  If the factor-code lengths
`dim C₁` and `dim D₁` are bounded by `a √n` (encoded without square roots by the two squared
inequalities), then one may choose the gadget sparsity `w` and the constant `K'` uniformly
from `Δ` and `a`.  Every supported linearly independent family has measurement gadgets
satisfying fast surgery conditions 1--3 and using at most `K' n (log₂ n + 1)³` degree-zero
ancilla cells per surgery. -/
theorem near_linear_ancilla_bound :
    ∀ Δ a : ℕ, ∃ w K' : ℕ, ∀ (C D : BasedComplex),
      IsTwoTerm C → IsTwoTerm D → BlockSparse C.bd 0 1 Δ →
      (C.dimAt 1) ^ 2 ≤ a ^ 2 * (tensor C D).dimAt 1 →
      (D.dimAt 1) ^ 2 ≤ a ^ 2 * (tensor C D).dimAt 1 →
      ∀ (t : ℕ) (c : Fin t → C.Cell → ZMod 2),
        (∀ i, C.IsCycle 1 (c i)) →
        LinearIndependent (ZMod 2) c →
        (∀ i,
          (∀ q, C.deg q = 0 →
            (Finset.univ.filter fun b =>
              C.deg b = 1 ∧ C.bd q b ≠ 0 ∧ c i b ≠ 0).card ≤ 2) ∨
          (∀ y : D.Cell, D.deg y ≠ 1)) →
        ∀ d : ℕ,
          (d : ℕ∞) ≤ (tensor C D).sysDist 1 →
          (d : ℕ∞) ≤ (tensor C D).cosysDist 1 →
          ∃ (G : Fin t → BasedComplex) (g : ∀ i, ChainMap (G i) C),
            (∀ i, IsMeasurementGadget (g i) (c i) w) ∧
            FastSurgeryCond1 (fun i => (g i).tensorId D) d ∧
            (∀ i, FastSurgeryCond2 (tensor (G i) D) d) ∧
            (∀ i, FastSurgeryCond3 ((g i).tensorId D)) ∧
            (∀ i,
              (tensor (G i) D).dimAt 0 ≤
                K' * (tensor C D).dimAt 1 *
                  (Nat.log 2 ((tensor C D).dimAt 1) + 1) ^ 3) := by sorry

end ConstTimeSurgeryHGP.Faithfulness
