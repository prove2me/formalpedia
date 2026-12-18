-- Prove2me | Theorems.hex_e8.hex_90.Thm_MixedPB_valueBased_payment_feasible
-- name    : MixedPB.valueBased_payment_feasible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:50:03.367474+00:00
-- url     : https://prove2.me/theorems/e8907fe0-5b7b-5ea7-959e-9fbcea03f73c
-- title:
--   Value-Based payments are feasible
-- statement:
--   **Value-Based payments are feasible.**
--
--   Let $\mu$ be a positive satisfaction function, so that the value of a project is
--   $$v(p)=\frac{|N_p|\,\mu(p)}{c(p)}.$$
--   Let $v^*$ be any real number. The Value-Based method (Method 4) charges voter $i$
--   $$\pi_i=\sum_{p\in P_0\cap A_i}\frac{\mu(p)}{\max\{v(p),v^*\}} .$$
--   Then $\pi_i\ge0$ for every voter, and
--   $$\sum_{i\in N}\pi_i\le c(P_0).$$
--
--   Each project $p\in P_0$ collects $|N_p|\mu(p)/\max\{v(p),v^*\}\le |N_p|\mu(p)/v(p)=c(p)$. Equality holds when $v(p)\ge v^*$, and the supporters are undercharged otherwise. So Value-Based is a valid pre-allocation payment profile for every threshold.
--
--   **Formalization Note** `PaymentFeasible I P₀ π` means $\pi\ge0$ and $\sum_i\pi_i\le c(P_0)$. The statement holds for every real `vstar`, not only the threshold value.
-- source:
--   arXiv:2606.23320v2, Section 4, Method 4 (Value-Based)

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

/-- Value-Based payments are feasible: they are nonnegative and sum to at most `c(P₀)`,
for every threshold value. -/
theorem valueBased_payment_feasible {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ)
    (P₀ : Finset P) (vstar : ℝ) :
    PaymentFeasible I P₀ (valueBasedPayment I μ P₀ vstar) := by sorry

end MixedPB
