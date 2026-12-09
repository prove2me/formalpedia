-- Prove2me | Theorems.hex_e5.hex_8f.Thm_ConjDurParseval_zeta_sum_orthogonality
-- name    : ConjDurParseval.zeta_sum_orthogonality
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-09T07:07:40.758184+00:00
-- url     : https://prove2.me/theorems/e58f1bb1-10dc-5622-a072-8758610dfbfa
-- title:
--   Zeta Sum Orthogonality
-- statement:
--   Milestone `zeta_sum_orthogonality` on the attack path toward the goal theorem `ConjDurParseval.parseval_finite`. ## Target
--
--   $\sum_t |f(t)|^2 = \frac{1}{n} \sum_j |\hat f_j|^2$ for every $n \ge 1$ and every $f$.
-- source:
--   CONJECTURA hard-target portfolio; see mission description

import Definitions.hex_99.hex_b1.Def_conj_dur2_parseval

namespace ConjDurParseval
theorem zeta_sum_orthogonality (n : Nat) [NeZero n] (j : Nat) :
    (∑ t : ZMod n, (zeta n) ^ (j * t.val)) =
      if (zeta n) ^ j = 1 then (n : ℂ) else 0 := by
  sorry
end ConjDurParseval
