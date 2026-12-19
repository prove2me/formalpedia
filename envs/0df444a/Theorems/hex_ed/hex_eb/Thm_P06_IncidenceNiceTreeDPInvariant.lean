-- Prove2me | Theorems.hex_ed.hex_eb.Thm_P06_IncidenceNiceTreeDPInvariant
-- name    : P06_IncidenceNiceTreeDPInvariant
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T23:44:38.878071+00:00
-- url     : https://prove2.me/theorems/edeb43bc-4d84-516f-8ef7-0ab89e08d384
-- title:
--   Exact subtree semantics for selector-synchronous incidence DP
-- statement:
--   For every commutative ring, variable-weight assignment, finite nice-tree syntax, and global clause-selector assignment, the recursively computed table equals its recursively interpreted subtree semantics. At joins both children are evaluated at the same selector function and their values multiply; forgetting a clause sums exactly its false and true selector branches; forgetting a variable leaves the processed incidence occurrence list unchanged.
-- source:
--   continue-incidence-ips/release-nice-tree-dp; informed by execute-incidence-tree-dp/IncidenceTreeDP.lean and continue-incidence-ips/IncidenceIPS.lean

import Definitions.hex_51.hex_5e.Def_P06_IncidenceNiceTreeDP

theorem P06_IncidenceNiceTreeDPInvariant {R : Type*} [CommRing R] {Clause Variable : Type*} [DecidableEq Clause] (x : Variable → R) : (∀ (t : P06IncidenceNiceTreeDP.NiceTree Clause Variable) (s : Clause → Bool), P06IncidenceNiceTreeDP.dpTable x t s = P06IncidenceNiceTreeDP.subtreeSemantics x t s) ∧ (∀ (l r : P06IncidenceNiceTreeDP.NiceTree Clause Variable) (s : Clause → Bool), P06IncidenceNiceTreeDP.dpTable x (.join l r) s = P06IncidenceNiceTreeDP.dpTable x l s * P06IncidenceNiceTreeDP.dpTable x r s) ∧ (∀ (c : Clause) (t : P06IncidenceNiceTreeDP.NiceTree Clause Variable) (s : Clause → Bool), P06IncidenceNiceTreeDP.dpTable x (.forgetClause c t) s = P06IncidenceNiceTreeDP.dpTable x t (Function.update s c false) + P06IncidenceNiceTreeDP.dpTable x t (Function.update s c true)) ∧ (∀ (v : Variable) (t : P06IncidenceNiceTreeDP.NiceTree Clause Variable), P06IncidenceNiceTreeDP.edgeList (.forgetVariable v t) = P06IncidenceNiceTreeDP.edgeList t) := by sorry
