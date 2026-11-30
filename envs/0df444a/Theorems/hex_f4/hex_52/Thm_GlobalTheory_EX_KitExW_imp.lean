-- Prove2me | Theorems.hex_f4.hex_52.Thm_GlobalTheory_EX_KitExW_imp
-- name    : GlobalTheory.EX.KitExW.imp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T09:51:55.036681+00:00
-- url     : https://prove2.me/theorems/f452a4c0-3e21-46a3-bdf4-c712f090b903
-- title:
--   Kit Ex W: imp
-- statement:
--   The Kit Ex W construction uses the imp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/DisjointExceptional.lean#L107-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/DisjointExceptional.lean#L107-L120

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab NumberField

theorem GlobalTheory.EX.KitExW.imp {la : ℝ} {Q Q' : PtProp} (h : KitExW la Q)
    (hQ : ∀ (C : FC) (cD ch : ℝ) (p : Pt C), Val C cD ch p.L → HostArith p.D.host → p.Has Q → p.Has Q') : KitExW la Q' := by sorry
