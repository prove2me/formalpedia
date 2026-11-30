-- Prove2me | Theorems.hex_f8.hex_6a.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_monicOf_labVec
-- name    : Formalism.MainNotions.N.PlaceLabelTeichmuller.monicOf_labVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:56:33.661496+00:00
-- url     : https://prove2.me/theorems/f86a4dd6-2e2d-5ff1-9b2b-9acd14edb61f
-- title:
--   Place Label Teichmuller: monic Of lab Vec
-- statement:
--   The Place Label Teichmuller construction uses the monic Of lab Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean#L501-L503
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean#L501-L503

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
attribute [local instance] Formalism.MainNotions.N.PlaceLabelTeichmuller.factG'
attribute [local instance] Formalism.MainNotions.N.PlaceLabelTeichmuller.neZeroG'

theorem Formalism.MainNotions.N.PlaceLabelTeichmuller.monicOf_labVec (σ' : D.ntypes.Par) (kv : Σ k : Fin 2, D.nd.PlG k) :
    Formalism.CyclotomicNorms.monicOf (labVec D σ' kv) = D.ntypes.labPar kv.1 σ' kv.2 := by sorry
