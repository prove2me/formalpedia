-- Prove2me | Theorems.hex_f1.hex_a4.Thm_Formalism_MainNotions_SumRepresentations_character_eq_first_off_l
-- name    : Formalism.MainNotions.SumRepresentations.character_eq_first_off_l
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:42:22.079983+00:00
-- url     : https://prove2.me/theorems/f1a46468-1b93-54dc-b8bc-ce25c127da2a
-- title:
--   Sum Representations: character eq first off l
-- statement:
--   The Sum Representations construction uses the character eq first off l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L828-L831
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L828-L831

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
  (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))) {ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))}
  {π : N.X i} {S : IdempotentChoiceData N i}

theorem Formalism.MainNotions.SumRepresentations.character_eq_first_off_l (w : PlE H) (hw : w ∉ placesOver H.E (N.l i)) (c : ℕ) (h1 : 1 ≤ c) (h2 : c ≤ R.t)
    (g : GE N) (hg : g ∈ Ine (F := H.E) (N.plOm.1 w)) : N.chi i c g = N.chi i 1 g := by sorry
