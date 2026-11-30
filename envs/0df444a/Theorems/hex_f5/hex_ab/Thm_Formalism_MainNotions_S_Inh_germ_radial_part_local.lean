-- Prove2me | Theorems.hex_f5.hex_ab.Thm_Formalism_MainNotions_S_Inh_germ_radial_part_local
-- name    : Formalism.MainNotions.S.Inh.germ_radial_part_local
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:37:47.38153+00:00
-- url     : https://prove2.me/theorems/f5ab508d-e7b8-5eb0-972e-62fd3d19b6c2
-- title:
--   Inh: germ radial part local
-- statement:
--   The Inh construction uses the germ radial part local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L91-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L91-L105

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR

theorem Formalism.MainNotions.S.Inh.germ_radial_part_local (L : Lev) (hw : RadialOperatorsWellDefinedOnGerms L) (Y : ℂ) (a b : Fin 2) (V : Set (Fin (L.r + 1) → ℂ))
    (hV : IsOpen V) : LocalOn V (germRadialPart L Y a b) := by sorry
