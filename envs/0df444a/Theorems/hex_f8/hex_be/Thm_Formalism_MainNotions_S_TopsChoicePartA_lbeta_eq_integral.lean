-- Prove2me | Theorems.hex_f8.hex_be.Thm_Formalism_MainNotions_S_TopsChoicePartA_lbeta_eq_integral
-- name    : Formalism.MainNotions.S.TopsChoicePartA.lbeta_eq_integral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:55:48.894415+00:00
-- url     : https://prove2.me/theorems/f8beedeb-bc80-48b0-9cf0-7d425913fc57
-- title:
--   Tops Choice Part A: lbeta eq integral
-- statement:
--   The Tops Choice Part A construction uses the lbeta eq integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/AuxiliarySlotStates.lean#L578-L580
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/AuxiliarySlotStates.lean#L578-L580

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_da.hex_f1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliarySlotStates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
open Formalism.QuantumDeterminants
attribute [instance] Lev.nWp Lev.iWp Lev.fWp Lev.nWq Lev.iWq Lev.fWq

theorem Formalism.MainNotions.S.TopsChoicePartA.lbeta_eq_integral (L : Lev) (h : L.Haar) (F F' : L.GF) :
    lbeta L h F F' = ∫ x : Fin (L.r + 1) → ℂ, (((∏ a : Fin L.r, Complex.normSq (cOf x a))⁻¹ : ℝ) : ℂ) *
      Formalism.MainNotions.S.hsInner (L.B (lJ L h F) x) (L.B (lJ L h F') x) := by sorry
