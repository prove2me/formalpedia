-- Prove2me | Theorems.hex_64.hex_8e.Thm_CouretOaiBridge01_StatusTransport_isolated_node_not_impacted
-- name    : CouretOaiBridge01.StatusTransport.isolated_node_not_impacted
-- status  : Proved
-- author  : @alexcour
-- created : 2026-11-08T21:01:43.322205+00:00
-- url     : https://prove2.me/theorems/648e97cd-ba12-4a91-ae91-ad270b5c82f3
-- title:
--   An unchanged node with no incoming edges is not impacted
-- statement:
--   For any edge relation and changed seeds, if $x$ is not changed and no node has an edge to $x$, then $x$ is not reachable from any changed seed.
--
--   Reachability includes paths of length zero.
-- source:
--   Alexandre Couret, https://github.com/alexcour/couret-finite-verifications/blob/d71ed2dafa9daa082f1a801b51d8a58abdb2c473/research/lean/CouretOaiBridge01/STAT_TRANS_03_DependencyGraph.lean#L72-L88, lines 72–88; source file SHA-256 4e4de934f82aabd60e1dbb0a688ba35489f034249c2859a3a500801ac79d1b30; theorem CouretOaiBridge01.StatusTransport.isolated_node_not_impacted

import Definitions.hex_f2.hex_8a.Def_Couret_STAT_TRANS_03_DependencyGraph_a12904c0d89d
import Mathlib.Data.Set.Basic
import Theorems.hex_97.hex_fa.Thm_CouretOaiBridge01_StatusTransport_not_impacted_of_unreachable
import Definitions.hex_a7.hex_64.Def_Couret_STAT_TRANS_02_ClaimContract_997da1c8f8df

/-!
# STAT-TRANS-03 — Dependency graph and differential invalidation

This file formalizes a minimal dependency graph for claim-contract invalidation.

Orientation:
  edge a b
means:
  b directly depends on a.

A change at a node propagates only to nodes reachable from that node.
The construction is deliberately generic and does not encode a global
"everything invalidates everything" policy.

No RH claim. No novelty claim.
-/

namespace CouretOaiBridge01
namespace StatusTransport

theorem isolated_node_not_impacted
    {α : Type*} {edge : α → α → Prop} {changed : α → Prop}
    {x : α}
    (hseed : ¬ changed x)
    (hin : ∀ y, ¬ edge y x) :
    ¬ Impacted edge changed x := by sorry
















end StatusTransport
end CouretOaiBridge01
