-- Prove2me | Theorems.hex_e0.hex_b2.Thm_P2M_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_inR__of_inR_91d1760ba167
-- name    : P2M_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_inR__of_inR_91d1760ba167
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:04:39.191909+00:00
-- url     : https://prove2.me/theorems/e0b2d2d7-86c7-5ddc-b0e8-e67a5b72bdf2
-- title:
--   P2 M Formalism Main Notions Type Prime Congruences Congruence Modules in R  of in R 91d1760ba167: P2 M Formalism Main Notions Type Prime Congruences Congruence Modules in R  of in R 91d1760ba167
-- statement:
--   The P2 M Formalism Main Notions Type Prime Congruences Congruence Modules in R  of in R 91d1760ba167 construction uses the P2 M Formalism Main Notions Type Prime Congruences Congruence Modules in R  of in R 91d1760ba167 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L118-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L118-L123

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
  (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))) (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i)))
  (π : N.X i) (S : IdempotentChoiceData N i)

theorem P2M_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_inR__of_inR_91d1760ba167 (hT : ∀ f ∈ N.T i, (fun x' => f (S.p x')) ∈ S.T') {a : N.X i → MatN N i}
    (ha : InR N i r a) : InR' N r S (fun x' => a (S.p x')) := by sorry

alias «Formalism».«MainNotions».«TypePrimeCongruences».«CongruenceModules».«inR'_of_inR» := P2M_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_inR__of_inR_91d1760ba167
