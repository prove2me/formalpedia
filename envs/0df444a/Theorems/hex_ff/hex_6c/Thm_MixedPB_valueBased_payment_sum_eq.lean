-- Prove2me | Theorems.hex_ff.hex_6c.Thm_MixedPB_valueBased_payment_sum_eq
-- name    : MixedPB.valueBased_payment_sum_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:04:45.1555+00:00
-- url     : https://prove2.me/theorems/ff6c560d-5a4c-5299-b4db-0115fd7fdc47
-- title:
--   Value-Based pays $c(P_0)$ exactly when $v^* \le v(p)$ on $P_0$
-- statement:
--   **Value-Based pays in full when the threshold is not binding.**
--
--   Let $\mu$ be a positive satisfaction function, with project values $v(p)=|N_p|\mu(p)/c(p)$. Let $v^*$ be a number with $v^*\le v(p)$ for every pre-selected project $p\in P_0$. Then the Value-Based payments
--   $$\pi_i=\sum_{p\in P_0\cap A_i}\frac{\mu(p)}{\max\{v(p),v^*\}}$$
--   pay for $P_0$ exactly:
--   $$\sum_{i\in N}\pi_i=c(P_0).$$
--
--   In this case Value-Based coincides with charging each supporter $\mu(p)\,c(p)/(|N_p|\mu(p))$ per project, which is Equal-Split for cost satisfaction. The threshold only lowers payments for projects whose value falls below $v^*$; this is the mechanism behind Corollary 1, where Equal-Split is shown to be Value-Based on multiwinner instances.
-- source:
--   arXiv:2606.23320v2, Section 4, Method 4 (Value-Based) and proof of Corollary 1

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open scoped BigOperators

namespace MixedPB

/-- When the threshold value does not exceed the value of any pre-selected project, the
Value-Based payments pay for `P₀` exactly. -/
theorem valueBased_payment_sum_eq {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ)
    (P₀ : Finset P) (vstar : ℝ) (hv : ∀ p ∈ P₀, vstar ≤ projectValue I μ p) :
    ∑ i, valueBasedPayment I μ P₀ vstar i = costSet I P₀ := by sorry

end MixedPB
