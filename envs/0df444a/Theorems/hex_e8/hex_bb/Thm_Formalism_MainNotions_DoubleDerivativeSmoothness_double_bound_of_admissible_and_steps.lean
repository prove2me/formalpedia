-- Prove2me | Theorems.hex_e8.hex_bb.Thm_Formalism_MainNotions_DoubleDerivativeSmoothness_double_bound_of_admissible_and_steps
-- name    : Formalism.MainNotions.DoubleDerivativeSmoothness.double_bound_of_admissible_and_steps
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:21:20.861157+00:00
-- url     : https://prove2.me/theorems/e8bb0214-9612-5cdd-ac68-62144dd66588
-- title:
--   Double Derivative Smoothness: double bound of admissible and steps
-- statement:
--   The Double Derivative Smoothness construction uses the double bound of admissible and steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DoubleBoundAndExtensionOfSmooth.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DoubleBoundAndExtensionOfSmooth.lean#L76-L81

import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Definitions.hex_3a.hex_4f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DoubleBoundAndExtensionOfSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DoubleDerivativeSmoothness
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BridgeLemma₄

theorem Formalism.MainNotions.DoubleDerivativeSmoothness.double_bound_of_admissible_and_steps (D : D7) (Ch Cg Cq : ℝ) (h : adm22 D Ch Cg Cq) (hS : DDSteps D Ch Cg Cq) :
    DoubleCosetBesselBound D Ch Cg Cq := by sorry
