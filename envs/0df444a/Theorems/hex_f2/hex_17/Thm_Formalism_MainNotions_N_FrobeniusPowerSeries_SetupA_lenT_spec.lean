-- Prove2me | Theorems.hex_f2.hex_17.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_SetupA_lenT_spec
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA.lenT_spec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:21:48.677125+00:00
-- url     : https://prove2.me/theorems/f217b108-3ae4-58f4-8612-2fe64c03606a
-- title:
--   Setup A: len T spec
-- statement:
--   The Setup A construction uses the len T spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LenTLeThree.lean#L240-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LenTLeThree.lean#L240-L255

import Definitions.hex_29.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmBoundsBOfAdm
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_7c.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InvSubOneSqLeInv
import Definitions.hex_e3.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LenTLeThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
variable {n : ℕ} [NeZero n] (th : ZMod n → Prop)

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA.lenT_spec (c : ZMod n) (hc : ¬ th (c + 1)) :
    1 ≤ lenT th c ∧ lenT th c ≤ n ∧ ¬ th (c - (lenT th c : ZMod n) + 1) ∧
      ∀ d : ℕ, 1 ≤ d → d < lenT th c → th (c - (d : ZMod n) + 1) := by sorry
