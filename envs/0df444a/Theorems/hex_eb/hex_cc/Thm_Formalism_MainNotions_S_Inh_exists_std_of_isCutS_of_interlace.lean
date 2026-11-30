-- Prove2me | Theorems.hex_eb.hex_cc.Thm_Formalism_MainNotions_S_Inh_exists_std_of_isCutS_of_interlace
-- name    : Formalism.MainNotions.S.Inh.exists_std_of_isCutS_of_interlace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:08:41.628431+00:00
-- url     : https://prove2.me/theorems/ebcc1976-eb68-5e42-b37b-4290950e1558
-- title:
--   Inh: exists std of is Cut S of interlace
-- statement:
--   The Inh construction uses the exists std of is Cut S of interlace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L877-L881
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L877-L881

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

theorem Formalism.MainNotions.S.Inh.exists_std_of_isCutS_of_interlace (D : Formalism.BasicNotions.D7) {k0 : ℕ} (hk : k0 + 1 = D.R.k) (L : LocBessel (k0 + 1) D.R.rS) (I : Set ℝ)
    (hε : ∀ i, L.ε i = epsSH D.R (Fin.cast (by rw [hk]) i)) (hc : L.c = cStd) (hI : Formalism.MainNotions.S.IsCutS L.u L.u' I)
    (hρ : ∃ ρ : Fin k0 → ℝ, Interlace L.u ρ ∧ Interlace L.u' ρ) : ∃ μsec, UnitaryLevelOperators.Std D hk L μsec I := by sorry
