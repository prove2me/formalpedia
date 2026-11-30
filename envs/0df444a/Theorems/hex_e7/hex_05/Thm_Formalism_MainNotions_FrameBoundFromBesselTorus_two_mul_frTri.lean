-- Prove2me | Theorems.hex_e7.hex_05.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_two_mul_frTri
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.two_mul_frTri
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:31:15.593136+00:00
-- url     : https://prove2.me/theorems/e705624b-1cca-5949-94e7-d88f5ac722c8
-- title:
--   Frame Bound From Bessel Torus: two mul fr Tri
-- statement:
--   The Frame Bound From Bessel Torus construction uses the two mul fr Tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BlockExponentKappaIdentity.lean#L125-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BlockExponentKappaIdentity.lean#L125-L128

import Definitions.hex_e6.hex_e1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RatioInvLeFrameFactor
import Definitions.hex_81.hex_5f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockExponentKappaIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.two_mul_frTri (d : ℕ) : 2 * frTri d = d * (d + 1) := by sorry
