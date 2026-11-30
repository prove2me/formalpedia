-- Prove2me | Theorems.hex_e9.hex_bf.Thm_Formalism_MainNotions_flipOneThree_Pf_D0_eq_numSeg_mul_add
-- name    : Formalism.MainNotions.flipOneThree.Pf.D0_eq_numSeg_mul_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:07:04.539122+00:00
-- url     : https://prove2.me/theorems/e9bf659f-2c20-5586-898e-1dabc89e3502
-- title:
--   Pf: D0 eq num Seg mul add
-- statement:
--   The Pf construction uses the D0 eq num Seg mul add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FourDepthLtConductorOfBounds.lean#L130-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FourDepthLtConductorOfBounds.lean#L130-L134

import Definitions.hex_b5.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NumBase
import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.D0_eq_numSeg_mul_add (K : Cst) (X : Dat) :
    X.D0 K = (numSeg X.TT : ℝ) * (K.CA * X.Y ^ 2 * (X.N₁ : ℝ) ^ 2 * X.k ^ 2 * lgA X.p X.a X.m +
      2 * (2 * X.N * X.k * Real.logb X.p X.a)) + 4 * (2 * X.N * X.k * Real.logb X.p X.a) := by sorry
