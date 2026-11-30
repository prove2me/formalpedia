-- Prove2me | Theorems.hex_e1.hex_d2.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_matQ_sum
-- name    : Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.matQ_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:49:34.824345+00:00
-- url     : https://prove2.me/theorems/e1d2e418-0eba-5b0d-92ea-b877abd1920c
-- title:
--   Congruence Modules: mat Q sum
-- statement:
--   The Congruence Modules construction uses the mat Q sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L231-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L231-L236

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

theorem Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.matQ_sum {ι : Type} (s : Finset ι) (A : ι → Matrix (Fin R.r) (Fin R.r) (N.O i)) (w : KOr N i) :
    matQ N (∑ k ∈ s, A k) w = ∑ k ∈ s, matQ N (A k) w := by sorry
