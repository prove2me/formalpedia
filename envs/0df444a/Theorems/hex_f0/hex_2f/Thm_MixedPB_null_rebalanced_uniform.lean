-- Prove2me | Theorems.hex_f0.hex_2f.Thm_MixedPB_null_rebalanced_uniform
-- name    : MixedPB.null_rebalanced_uniform
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:43:17.455488+00:00
-- url     : https://prove2.me/theorems/f02f70f8-bd99-5aab-86b6-e7a08a9f0074
-- title:
--   Null pre-allocation gives every voter alpha B / n
-- statement:
--   **Null pre-allocation gives every voter the fair share $\alpha B/n$.**
--
--   Fix a PB instance with voters $N=\{1,\dots,n\}$ and budget $B>0$, and an available MES share $\alpha\ge0$. Under the Null pre-allocation method (Method 1), no voter pays anything in stage 1, $\pi_i=0$. The rebalancing step of Definition 7 then chooses nonnegative MES budgets $(b_i)_{i\in N}$ with $\sum_ib_i=\alpha B$ maximizing $\min_i(\pi_i+b_i)=\min_ib_i$.
--
--   Every such rebalanced profile is the uniform one:
--
--   $$
--   b_i=\frac{\alpha B}{n}\qquad\text{for every voter } i\in N .
--   $$
--
--   So MES with Null pre-allocation is plain MES with equal budgets on the available budget $\alpha B$, as described for Method 1 (in Example 2, every voter gets $b_i=2$).
--
--   **Formalization Note** Uses `IsRebalanced` from the platform definitions. The Null payment profile is the constant function $0$.
-- source:
--   arXiv:2606.23320v2, Section 3, Method 1 (Null) and Example 2 (each voter pays 0 and gets an MES budget of b_i = 2); Definition 7

import Definitions.hex_c0.hex_5b.Def_MixedPB_Preallocation

set_option autoImplicit false

namespace MixedPB

/-- Null pre-allocation (Method 1): when all stage-1 payments are zero, the rebalancing step of
Definition 7 gives every voter exactly the fair share `α B / n` of the available budget. -/
theorem null_rebalanced_uniform {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (hα : 0 ≤ α) (b : Fin n → ℝ)
    (hb : IsRebalanced I α (fun _ => 0) b) (i : Fin n) :
    b i = α * I.budget / n := by sorry

end MixedPB
