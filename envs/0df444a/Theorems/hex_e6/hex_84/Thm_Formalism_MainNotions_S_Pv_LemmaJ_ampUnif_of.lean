-- Prove2me | Theorems.hex_e6.hex_84.Thm_Formalism_MainNotions_S_Pv_LemmaJ_ampUnif_of
-- name    : Formalism.MainNotions.S.Pv.LemmaJ.ampUnif_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:47:28.205136+00:00
-- url     : https://prove2.me/theorems/e684d7ae-fc12-415b-a17e-257458728bb5
-- title:
--   Lemma J: amp Unif of
-- statement:
--   The Lemma J construction uses the amp Unif of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/AmpUnif.lean#L91-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/AmpUnif.lean#L91-L128

import Definitions.hex_58.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_LemmaJ
import Definitions.hex_84.hex_25.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpUnif
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.LemmaJ
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.S.ThB

theorem Formalism.MainNotions.S.Pv.LemmaJ.ampUnif_of (hAO : AmpOrbU) (hBC : BigCellEq) (hRC : RootCmp) (hNZ : AmpNZ) : AmpUnif := by sorry
