-- Prove2me | Theorems.hex_f5.hex_a2.Thm_DistPrefMarket_claim_1
-- name    : DistPrefMarket.claim_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:06.846243+00:00
-- url     : https://prove2.me/theorems/f5a2bf52-f8d6-57fe-9ed1-d0b6e0741ffe
-- title:
--   Claim 1 — strict exchanged-set comparison in the minimal counterexample
-- statement:
--   Assume upper bound and the proof-local tuple $(T,S,S',i)$ that globally minimizes $|S\setminus S'|$ among base-exchange violations, together with equation (4). Then for every $j\in(S\setminus S')\setminus\{i\}$ and $k\in S'\setminus S$, $S'$ is strictly preferred to $(S'\setminus\{k\})\cup\{j\}$.
--
--   Differences from the source:
--   - encoding: the premises inherited from the surrounding proof are explicit binders.
-- source:
--   arXiv:2602.08035v3, Claim 1 in the proof of Theorem 1, p. 49, PDF 49

import Definitions.hex_cd.hex_de.Def_DistPrefMarket_SchoolModel

namespace DistPrefMarket

/-- Claim 1 in the proof of Theorem 1 (arXiv:2602.08035v3, p. 49). The statement carries
the inherited globally minimal base-exchange violation and equation (4); it is not asserted
for arbitrary frontier pairs. -/
theorem claim_1 {Student : Type*} [Fintype Student] [DecidableEq Student] [Nonempty Student]
    (M : SchoolModel Student) (hub : HasUpperBound M) (T A B : Finset Student) (i : Student)
    (hmin : IsMinimalBaseExchangeViolation M T A B i)
    (heq4 : ∀ b ∈ B \ A, StrictPref M A (insert b (A.erase i))) :
    ∀ j ∈ (A \ B).erase i, ∀ k ∈ B \ A,
      StrictPref M B (insert j (B.erase k)) := by sorry

end DistPrefMarket
