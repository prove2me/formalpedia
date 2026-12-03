-- Prove2me | Theorems.hex_ec.hex_26.Thm_CityCoin_blum_committer
-- name    : CityCoin.blum_committer
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-02T02:14:17.672559+00:00
-- url     : https://prove2.me/theorems/ec264d62-3b8a-5294-b599-ebaf702085fd
-- title:
--   Blum's coin flip against a malicious committer
-- statement:
--   With an honest receiver (uniform key and bit), for every committer and $\beta$: $\Pr[\text{valid opening}\wedge a\oplus b=\beta]\le\tfrac12+\tfrac12\,\mathrm{advBind}$, where advBind is the success of the fixed rewinding reduction.
-- source:
--   Blum, Coin Flipping by Telephone, CRYPTO 1981, https://www.iacr.org/cryptodb/data/paper.php?pubkey=917

import Mathlib
import Definitions.hex_0f.hex_cd.Def_CityCoin

namespace CityCoin

/-- **Blum's coin flip against a malicious committer.** With an honest receiver, for every
committer and every target bit `β`, the probability that the committer opens validly and the
output is `β` is at most `1/2` plus half the binding advantage of the rewinding reduction. -/
theorem blum_committer (Cm : Commit) (A : Committer Cm) (β : Bool) :
    prob (blumWinsCommitter Cm A β) ≤ 1 / 2 + advBind Cm A / 2 := by sorry

end CityCoin
