-- Prove2me | Theorems.hex_e8.hex_43.Thm_Sublemma_Analysis_LinearProjection_proj_lip
-- name    : Sublemma.Analysis.LinearProjection.proj_lip
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T18:43:17.062154+00:00
-- url     : https://prove2.me/theorems/e8432eeb-0270-5320-b2b4-cecb0f7bc553
-- title:
--   Coordinate projection is 1-Lipschitz
-- statement:
--   The coordinate projection $\text{proj} : \mathbb{E}^{n+1} \to \mathbb{E}^n$ is $1$-Lipschitz.
-- source:
--   https://github.com/1-13rm0d/sublemma/blob/main/lemmas/Sublemma/Analysis/LinearProjection.lean

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Lipschitz
import Definitions.hex_6c.hex_3d.Def_Sublemma_Analysis_LinearProjection_defs

namespace Sublemma.Analysis.LinearProjection
theorem proj_lip {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} : LipschitzWith 1 (proj (𝕜 := 𝕜) (n := n)) := by sorry
end Sublemma.Analysis.LinearProjection
