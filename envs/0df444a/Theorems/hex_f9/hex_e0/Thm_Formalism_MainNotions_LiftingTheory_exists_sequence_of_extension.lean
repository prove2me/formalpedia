-- Prove2me | Theorems.hex_f9.hex_e0.Thm_Formalism_MainNotions_LiftingTheory_exists_sequence_of_extension
-- name    : Formalism.MainNotions.LiftingTheory.exists_sequence_of_extension
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:01:19.673483+00:00
-- url     : https://prove2.me/theorems/f9e056ae-368d-589a-896b-287e9ded461b
-- title:
--   Lifting Theory: exists sequence of extension
-- statement:
--   The Lifting Theory construction uses the exists sequence of extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowUniformizerFactorisation.lean#L608-L613
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowUniformizerFactorisation.lean#L608-L613

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Finset
variable {α : Type} (Q : ℕ → (ℕ → α) → Prop) (a : α) (h1 : ∀ c : ℕ → α, c 0 = a → Q 1 c)
  (hstep : ∀ R : ℕ, 1 ≤ R → ∀ c : ℕ → α, Q R c → ∃ e, Q (R + 1) (Function.update c R e))
include h1 hstep

theorem Formalism.MainNotions.LiftingTheory.exists_sequence_of_extension (hcongr : ∀ (R : ℕ) (c c' : ℕ → α), (∀ r < R, c r = c' r) → Q R c → Q R c') :
    ∃ c : ℕ → α, c 0 = a ∧ ∀ R : ℕ, 1 ≤ R → Q R c := by sorry
