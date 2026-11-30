-- Prove2me | Theorems.hex_e6.hex_27.Thm_Formalism_MainNotions_G_ExtremalProjector_pf_dual
-- name    : Formalism.MainNotions.G.ExtremalProjector.pf_dual
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:52:11.020201+00:00
-- url     : https://prove2.me/theorems/e627e1fd-5024-5ba8-9bae-532864015470
-- title:
--   Extremal Projector: pf dual
-- statement:
--   The Extremal Projector construction uses the pf dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RestPairOf.lean#L64-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RestPairOf.lean#L64-L69

import Definitions.hex_77.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPair
import Definitions.hex_51.hex_d1.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPairOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.ExtremalProjector.pf_dual (E : GLOps n K V) (x y : Fin n) (c T : ℕ) : pf (dualOps E) x y c T = pf E y x c T := by sorry
