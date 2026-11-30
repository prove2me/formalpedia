-- Prove2me | Theorems.hex_de.hex_22.Thm_Formalism_MainNotions_G_Joints_isoPolDer_X
-- name    : Formalism.MainNotions.G.Joints.isoPolDer_X
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:33:08.165507+00:00
-- url     : https://prove2.me/theorems/de228201-37f7-5f9e-95b5-6dc616c751ba
-- title:
--   Joints: iso Pol Der X
-- statement:
--   The Joints construction uses the iso Pol Der X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2232-L2241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2232-L2241

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {r : ℕ}

theorem Formalism.MainNotions.G.Joints.isoPolDer_X (LL : Letters ι) (S : Set ι) (a b : Fin r) (l : ι) (c : Fin r) :
    isoPolDer K LL S a b (X (l, c)) =
      if l ∈ S then (if LL.vec l then (if c = b then X (l, a) else 0) else (if c = a then -X (l, b) else 0))
      else 0 := by sorry
