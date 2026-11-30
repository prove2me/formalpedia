-- Prove2me | Theorems.hex_de.hex_3f.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_teich_ne_zero
-- name    : Formalism.MainNotions.N.PlaceLabelTeichmuller.teich_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:32:24.874197+00:00
-- url     : https://prove2.me/theorems/de3f876d-80f8-554e-9811-897cf4977b52
-- title:
--   Place Label Teichmuller: teich ne zero
-- statement:
--   The Place Label Teichmuller construction uses the teich ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean#L759-L765
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean#L759-L765

import Mathlib
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f8.hex_13.Def_Formalism_PadicSubsetSums_StableGradedCounts_FixedByAutomorphismInField
import Definitions.hex_d8.hex_14.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRGoodDualStable
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PlaceLabelTeichmuller
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Polynomial
variable (D : D7)
attribute [local instance] Formalism.MainNotions.N.PlaceLabelTeichmuller.factG''
attribute [local instance] Formalism.MainNotions.N.PlaceLabelTeichmuller.neZeroG''

theorem Formalism.MainNotions.N.PlaceLabelTeichmuller.teich_ne_zero (k : Fin 2) (x : Formalism.CyclotomicNorms.Fbar (D.host.g k)) (hx : x ≠ 0) :
    D.ntypes.teichC k x ≠ 0 := by sorry
