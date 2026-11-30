-- Prove2me | Theorems.hex_db.hex_83.Thm_DerivativeChainClusterAnchor_integer_block_root_bound
-- name    : DerivativeChainClusterAnchor.integer_block_root_bound
-- status  : Proved
-- author  : @labuka
-- created : 2026-10-26T23:09:17.124171+00:00
-- url     : https://prove2.me/theorems/db8394e8-f958-4800-98db-7d96d95549e7
-- title:
--   Uniform integer-block root envelope
-- statement:
--   For an integer j≥2 and a real B≥0, (1+Bj)^(1/j) ≤ 2+4√B/(j√j). The power is the real power.
-- source:
--   New frozen formal source /Users/amal/.codex/worktrees/prove2me-sync-20261026/derivative-chain-prize/submission_sync/new_formal/cluster_anchor/ClusterIntegerBlocks.lean, lines 40-67, SHA-256 6b45417e01fe361519eac9944c121dc6934994fdefc26bbafddce067f6fe1ed1. The source manifest pins the author receipts and analytic provenance. This new code is not attributed to the older public checkpoint. Mathematical source checkpoint f6f9312a25cdfb1cc2c359eb04374ae01c451978: /Users/amal/.codex/worktrees/prove2me-sync-20261026/derivative-chain-prize/submission_sync/platform/new_analytic/analytic_sources/cluster/source_provenance/PROOF.md, SHA-256 58372fc49757644245d40862747bcba5a45990d6e2d3140f51b913629a2090df; /Users/amal/.codex/worktrees/prove2me-sync-20261026/derivative-chain-prize/submission_sync/platform/new_analytic/analytic_sources/cluster/source_provenance/RESULT.md, SHA-256 32d429f3fdcc4e6ef33dbd5eeaa34d57ae0e0befad59d01cc01bee0cc1a90b9c; /Users/amal/.codex/worktrees/prove2me-sync-20261026/derivative-chain-prize/submission_sync/platform/new_analytic/analytic_sources/cluster/source_provenance/VERIFICATION.md, SHA-256 29d6e418d33b3a3eae2f5ac59bc979c87b90e4288066c4a24705670ed682386a.

import Mathlib
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainClusterAnchor
end DerivativeChainClusterAnchor
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainExtremal
end DerivativeChainExtremal
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate

set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped BigOperators
open DerivativeChainClusterAnchor

theorem DerivativeChainClusterAnchor.integer_block_root_bound (j : ℕ) (hj : 2 ≤ j) (B : ℝ) (hB : 0 ≤ B) :
    (1+B*(j:ℝ))^((j:ℝ)⁻¹) ≤ 2+4*Real.sqrt B/((j:ℝ)*Real.sqrt (j:ℝ)) := by sorry
