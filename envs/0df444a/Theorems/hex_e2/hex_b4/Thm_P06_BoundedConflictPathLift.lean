-- Prove2me | Theorems.hex_e2.hex_b4.Thm_P06_BoundedConflictPathLift
-- name    : P06_BoundedConflictPathLift
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T22:28:18.063929+00:00
-- url     : https://prove2.me/theorems/e2b4f753-acb6-5885-a499-9356c2f683ca
-- title:
--   Bounded distinct conflicts lift explicit path partitions to ordinary source identities
-- statement:
--   For every finite coordinate type, native polynomial family F over F₂ and natural d, replacing one conflicting pair gives an exact lift with two fewer query factors and residual weight degree at most path length minus two. The bad-path sum has source degree at most one, vanishes at zero slots and substitutes to the path weight times H_d evaluated on its conflict flags. It therefore lifts the weight whenever the number of distinct conflicting coordinates is between 1 and d. A factorization of a witnessed weight as F_j times r gives a lift Y_j times r. For any explicitly indexed finite family whose weights sum to one as ordinary polynomials, if every supplied lift is valid and each path without one satisfies the conflict bound, the assembled certificate is zero at zero slots and one after native substitution in the ordinary polynomial ring.
-- source:
--   New Lean formalization of the explicit-path algebra in P06:v3:20261218T114545Z:01, proof paragraphs 1–2 (parent 43b127d0c7003ab0db806c375bc1201f4898c549; a5d37335.json SHA-256 2fc3b41c0c5a76c930c280dc7ea23c3e2718e53b94a677a78e08318a0b6d9a5f). The support promise uses the public theorem P06_ConflictSelectorHierarchy. No graph compression, path-discovery, automaton, circuit-size or general IPS result is claimed.

import Definitions.hex_70.hex_13.Def_P06_BoundedConflictPathModel

theorem P06_BoundedConflictPathLift : ConflictPath.Statement := by sorry
