-- Prove2me | Theorems.hex_ec.hex_3f.Thm_PrimePairSieve_reciprocal_mass_table_1300000_72
-- name    : PrimePairSieve.reciprocal_mass_table_1300000_72
-- status  : Proved
-- author  : @moona3k
-- created : 2026-10-04T23:00:55.003784+00:00
-- url     : https://prove2.me/theorems/ec3fea2e-ac92-4c0c-b286-5bb34055579a
-- title:
--   Certified sieve-weight masses on [424858,442023]
-- statement:
--   For the literal squarefree sieve weight $w$ of the registered reciprocal threshold, this certificate verifies 2 specified interval masses within [424858,442023]. For each listed triple $(a,b,M)$,
--
--   $$M/10^8\le\sum_{a\le n\le b}w(n).$$
--
--   The exact triples appear in the formal statement. The proof checks 1,852 selected rows, 966 distinct prime certificates, their factorizations, exact weights, index bounds, strict ordering, and downward-rounded integer masses. Omitted nonnegative weights are permitted. The selected-weight cutoff $1/16000$ is a generator choice and is not a trusted hypothesis.
--
--   These masses can be reused at later reciprocal endpoints after checking disjointness and containment. This result alone does not assert the reciprocal threshold on this interval. Source: the finite-subset mass certificate derived from [the accepted batch soundness theorem](https://prove2.me/theorems/ad4bcc2f-0185-49a3-a4b5-1f232307b1c2), for [the registered reciprocal threshold](https://prove2.me/theorems/dd059254-26a3-414d-be7b-44976fbe068b). This is a formal computational certificate, not a new analytic estimate.
-- source:
--   Finite certificate for https://prove2.me/theorems/dd059254-26a3-414d-be7b-44976fbe068b; exact argument and scope in the statement.

import Definitions.hex_d4.hex_e1.Def_PrimePairSieve_ReciprocalMass
open scoped BigOperators
set_option autoImplicit false

theorem PrimePairSieve.reciprocal_mass_table_1300000_72 :
    PrimePairSieve.ReciprocalMass.Valid 100000000 {⟨424858,433355,14944194⟩,
⟨433356,442023,15275245⟩} := by sorry
