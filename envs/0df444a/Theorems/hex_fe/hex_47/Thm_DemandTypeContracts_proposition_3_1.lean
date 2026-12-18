-- Prove2me | Theorems.hex_fe.hex_47.Thm_DemandTypeContracts_proposition_3_1
-- name    : DemandTypeContracts.proposition_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:04:21.59127+00:00
-- url     : https://prove2.me/theorems/fe4765b2-f7a7-5aff-9ab6-36e5bac3d238
-- title:
--   Proposition 3.1 (corrected: nonzero normals, monotone functions)
-- statement:
--   Within the monotone nonnegative set functions, gross substitutes and gross complements are exact demand-type families, with respectively the nonzero ternary vectors with at most one positive and at most one negative coordinate, and the nonzero same-sign ternary vectors.
--
--   Differences from the source:
--   - correction: the printed cover descriptions includes the zero vector → the cover contains only nonzero vectors; reason: 0 is never normal to a facet (boundary convention; V(f1) on p. 12 and the minimality proofs use only nonzero vectors)
--   - correction: exactness among all set functions f : 2^[n] → R≥0 → exactness among monotone set functions (classes and demand types restricted to monotone f); reason: Definitions 2.1–2.3 quantify over prices p ≥ 0 only, and the paper states on p. 7 that it focuses on monotone set functions; without monotonicity the printed claim is false (DISPROOF.md); counterexamples: for GS, n = 2, f(∅) = 10 and f(S) = 0 otherwise: at every p ≥ 0 only ∅ is demanded, so f is GS and gross complements, but at p = (−5,−5) exactly ∅ and {1,2} are demanded, so (1,1) ∈ V(f); for gross complements, n = 3, f(∅) = 30, f({1,2}) = f({3}) = 20 and f(S) = 0 otherwise, which is gross complements on p ≥ 0 but has (1,1,−1) ∈ V(f) at p = (−6,−6,−12)
-- source:
--   arXiv:2604.15125v1, Proposition 3.1, p. 14

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Proposition 3.1, p. 14; exactness is within the paper's monotone
set functions (p. 7), since the GS and gross-complements conditions quantify over `p ≥ 0` only. -/
theorem proposition_3_1 :
    IsMonotoneExactCoverFamily grossSubstitutesClass gsCover ∧
      IsMonotoneExactCoverFamily grossComplementsClass gcCover := by sorry

end DemandTypeContracts
