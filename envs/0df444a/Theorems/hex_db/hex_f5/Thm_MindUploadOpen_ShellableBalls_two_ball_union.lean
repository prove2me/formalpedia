-- Prove2me | Theorems.hex_db.hex_f5.Thm_MindUploadOpen_ShellableBalls_two_ball_union
-- name    : MindUploadOpen.ShellableBalls.two_ball_union
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:13:12.498652+00:00
-- url     : https://prove2.me/theorems/dbf5087b-5d7d-51d8-b3cf-7f6a5cb6a10a
-- title:
--   Known result: planar convex-union realization of 2-dimensional simplicial balls
-- statement:
--   Every finite simplicial complex whose geometric realization is homeomorphic to the 2-dimensional closed ball can be realized as the nerve of a family of open convex sets in 2-dimensional real space whose union is also convex.
-- source:
--   R. Amzi Jeffs and Isabella Novik, Convex Union Representability and Convex Codes, arXiv:1808.03992v2 (2019-04-01), https://arxiv.org/html/1808.03992v2 . Corollary 8.11, with the simplicial-ball convention in the preceding paragraph of Section 8. This is an established result, not a new open question.

import Definitions.hex_cf.hex_0f.Def_MOP_ShellableBalls

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SimplicialLift
open MindUploadOpen.ConvexUnionGap
open MindUploadOpen.AlexanderUnion
open MindUploadOpen.ShellableBalls

theorem MindUploadOpen.ShellableBalls.two_ball_union
    (n : ℕ) (K : Code n) (hK : IsSimplicial K)
    (hball : IsBallOfDim K 2) :
    UnionRepresentable n 2 K := by sorry
