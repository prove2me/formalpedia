-- Prove2me | Theorems.hex_ec.hex_1c.Thm_SeymourMFMC_Binary_exists_minCE
-- name    : SeymourMFMC.Binary.exists_minCE
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:53:16.621136+00:00
-- url     : https://prove2.me/theorems/ec1c6177-fdd7-5e04-9642-63ddb60364ea
-- title:
--   Existence of a minimal counterexample (5.2)–(5.8)
-- statement:
--   Let $\beta$ be an infinite type (so that elements can always be replicated by new ones). If some binary clutter on $\beta$ without a $Q_6$ minor is not Mengerian, then there is a minimal counterexample $\mathbf L$ on $\beta$ in the sense of (5.2)–(5.8) (the definition `MinCE`).
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, J. Combin. Theory Ser. B 23, 189-222, https://doi.org/10.1016/0095-8956(77)90031-4, pp. 209-210, (5.2)-(5.8)

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5

namespace SeymourMFMC.Binary

/-- Seymour 1977, (5.2)–(5.8), pp. 209–210: over a type with infinitely many elements (so that
replication is always possible), if some binary clutter without a `Q₆` minor is not Mengerian,
then a minimal counterexample `MinCE` exists. -/
theorem exists_minCE {β : Type*} [DecidableEq β] [Infinite β] (L : Finset (Finset β))
    (hL : IsClutter L) (hbin : IsBinary L) (hQ6 : ¬ HasQ6Minor L) (hM : ¬ IsMengerian L) :
    ∃ L' : Finset (Finset β), MinCE L' := by sorry
end SeymourMFMC.Binary
