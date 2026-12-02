-- Prove2me | Theorems.hex_db.hex_ac.Thm_LaverTable_FiniteTable_q5_from_threshold
-- name    : LaverTable.FiniteTable.q5_from_threshold
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-02T09:26:48.648012+00:00
-- url     : https://prove2.me/theorems/dbac479e-0c37-50f8-a30a-5094c5fb2916
-- title:
--   A threshold yields a least threshold
-- statement:
--   If the first row of the table of size $2^m$ has period at least $32$, then there is a $k\le m$ realizing $q(5)$ for that family.
--
--   In symbols, from $\mathrm{PeriodAtLeast32}(F(m))$ one obtains $\exists k\le m,\ Q_5(F,k)$. This is the well-ordering step: once the threshold is reached somewhere, the least stage at which it is reached exists.
--
--   **Formalization Note.** The conclusion does not assert $k=m$ or uniqueness of $k$; uniqueness follows separately from the structure of the defining equations.
-- source:
--   Definition of $q(n)=\min\{N\mid p(N)\ge 2^n\}$, https://en.wikipedia.org/wiki/Laver_table

import Definitions.hex_16.hex_57.Def_LaverTable_Period
set_option autoImplicit false

namespace LaverTable.FiniteTable

theorem q5_from_threshold (family : BinaryFamily) (m : Nat)
    (hm : PeriodAtLeast32 (family m)) : ∃ k, k ≤ m ∧ Q5At family k := by
  sorry

end LaverTable.FiniteTable
