-- Prove2me | Theorems.hex_e1.hex_3a.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_matQ_mul
-- name    : Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.matQ_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:49:34.261133+00:00
-- url     : https://prove2.me/theorems/e13ac924-5111-5559-9512-0f1d547af6b2
-- title:
--   Congruence Modules: mat Q mul
-- statement:
--   The Congruence Modules construction uses the mat Q mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L213-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L213-L216

import Definitions.hex_66.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_TypePrimeCongruences
import Definitions.hex_00.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InSpanAdd
import Definitions.hex_05.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_CongruenceAnnihilatesCharacterPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TypePrimeCongruences Formalism.MainNotions.TypePrimeCongruences.CongruenceModules
open Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}

theorem Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.matQ_mul (A B : Matrix (Fin R.r) (Fin R.r) (N.O i)) (w : KOr N i) :
    matQ N (A * B) w = matQ N A (matQ N B w) := by sorry
