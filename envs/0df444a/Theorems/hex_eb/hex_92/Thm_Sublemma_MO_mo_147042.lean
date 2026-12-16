-- Prove2me | Theorems.hex_eb.hex_92.Thm_Sublemma_MO_mo_147042
-- name    : Sublemma.MO.mo_147042
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:34.448355+00:00
-- url     : https://prove2.me/theorems/eb920d24-742f-5287-a988-447fa903d068
-- title:
--   Sum of all multinomial coefficients of fixed degree
-- statement:
--   For nonnegative integers $s,n$, sum the multinomial coefficients over all ordered $s$-tuples of nonnegative integers with sum $n$. The result is $s^n$, with $0^0=1$.
-- source:
--   https://mathoverflow.net/questions/147042

import Mathlib.Data.Nat.Choose.Multinomial

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_147042 : ∀ s n : ℕ,
    (∑ k ∈ (Finset.univ : Finset (Fin s)).piAntidiag n,
      Nat.multinomial (Finset.univ : Finset (Fin s)) k) = s ^ n := by sorry
end Sublemma.MO
