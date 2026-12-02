-- Prove2me | Theorems.hex_e1.hex_84.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_congruence_annihilates_rho_part
-- name    : Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.congruence_annihilates_rho_part
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:51:33.806249+00:00
-- url     : https://prove2.me/theorems/e184bc3a-e423-53e5-bf77-0a02138522cf
-- title:
--   Congruence Modules: congruence annihilates rho part
-- statement:
--   The Congruence Modules construction uses the congruence annihilates rho part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L311-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L311-L366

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

theorem Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.congruence_annihilates_rho_part (hG : GoodCongruenceObjects N r ρ π S) (φ : (S.X' → MatN N i) →ₗ[N.O i] KOr N i) (w : KOr N i)
    (h1 : ∀ a, InR' N r S a → ∀ y, InY N r S y → φ (a * y) = matQ N (S.ψρ a) (φ y))
    (h2 : ∀ γ : GE N, φ (yg N r S γ) =
      matQ N ((((chiU N i 1 γ)⁻¹ : (N.O i)ˣ) : N.O i) • rhoO N i ρ π γ - 1) w) :
    del51 N S S.π' ^ 2 • w = 0 := by sorry
