-- Prove2me | Theorems.hex_de.hex_ef.Thm_Formalism_MainNotions_LemmaBAlt_twist_substitution_eq_action
-- name    : Formalism.MainNotions.LemmaBAlt.twist_substitution_eq_action
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:47:30.265407+00:00
-- url     : https://prove2.me/theorems/deeff00c-c9e3-40cb-a310-8d3eb989634e
-- title:
--   Lemma BAlt: twist substitution eq action
-- statement:
--   The Lemma BAlt construction uses the twist substitution eq action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L26-L27

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {R R' B B' : Type*} [CommRing R] [CommRing R'] [CommRing B] [CommRing B'] {ι : Type*} {n : ℕ}
  (LL : Letters ι) (S : Set ι)

theorem Formalism.MainNotions.LemmaBAlt.twist_substitution_eq_action (j : Fin n) :
    twistSub (R := R) LL S j = twistedMatrixSubstitution LL S (coefL R n) (twistMat R n j 1) (twistMat R n j (-1)) := by sorry
