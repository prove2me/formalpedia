-- Prove2me | Theorems.hex_fa.hex_d3.Thm_MindUploadingTheory_collision_forces_target_error
-- name    : MindUploadingTheory.collision_forces_target_error
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:47:08.47932+00:00
-- url     : https://prove2.me/theorems/fad3e117-6b01-5b38-991d-c9f2d74220bc
-- title:
--   An invisible target difference forces reconstruction error
-- statement:
--   Whenever two admissible states produce the same measurement, every deterministic decoder has error at least half the distance between their targets on at least one of those states. The claim includes a zero target separation and does not claim that all unobserved state differences affect the target.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), K01 deterministic case; D01-L1. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU ; pinned source: https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . The exact selected mathematical formulation and its restrictions are reproduced in the proposal.

import Mathlib.Topology.MetricSpace.Basic

namespace MindUploadingTheory

theorem collision_forces_target_error
    {X Y Z : Type} [MetricSpace Z]
    (g : X → Y) (h : X → Z) (D : Y → Z)
    (x x' : X) (heq : g x = g x') :
    dist (h x) (h x') / 2 ≤
      max (dist (D (g x)) (h x)) (dist (D (g x')) (h x')) := by sorry

end MindUploadingTheory
