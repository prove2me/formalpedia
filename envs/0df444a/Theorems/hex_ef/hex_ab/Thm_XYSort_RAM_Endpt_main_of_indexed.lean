-- Prove2me | Theorems.hex_ef.hex_ab.Thm_XYSort_RAM_Endpt_main_of_indexed
-- name    : XYSort.RAM.Endpt.main_of_indexed
-- status  : Proved
-- author  : @orz
-- created : 2026-12-16T09:49:36.530579+00:00
-- url     : https://prove2.me/theorems/efab724c-2241-5908-b4bf-b854abe48b63
-- title:
--   A reduction from sorting $X+Y$ to indexed integer ranks
-- statement:
--   Suppose a fixed solver writes the bounded integer model and a fixed search program computes the prescribed ranks from its prefix index. Assume the word capacity, working memory, error probability and running time guarantees of the two routines.
--
--   Let $T$ be the running time and let $b(n)=n^2(1+\lfloor\log_2\lfloor\log_2 n\rfloor\rfloor)$. Under this hypothesis a single Las Vegas word program sorts the $n^2$ indexed sums, with repetitions, for every pair of length-$n$ real lists. For some fixed $C>0$ and all sufficiently large $n$, uniformly over both inputs,
--
--   $$
--   \mathbb E[T]\le Cb(n),\qquad \Pr[T>Cb(n)]\le Cn^{-5}.
--   $$
--
--   The reduction identifies the exact search information the final comparison stage needs from the integer model.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 14–18, Sections 6.1–6.5. The statement records an intermediate step of the formal proof.

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces

namespace XYSort.RAM.Endpt
open Finset Filter
variable {n d : ℕ} [NeZero d]
theorem main_of_indexed (impl : ∃ solver seek C f e k c,
    WritesModel solver seek C f e k c ∧ RanksFromIndex seek c) :
    ∃ P : Program, lasVegas P ∧
      ∃ C n₀ : ℕ, 0 < C ∧ 2 ≤ n₀ ∧
        ∀ n ≥ n₀, ∀ X Y : Fin n → ℝ,
          meanAtMost P X Y (C * budget n) ∧
          tailProb P X Y (C * budget n) * (n : ℝ)^5 ≤ (C : ℝ) := by sorry
end XYSort.RAM.Endpt
