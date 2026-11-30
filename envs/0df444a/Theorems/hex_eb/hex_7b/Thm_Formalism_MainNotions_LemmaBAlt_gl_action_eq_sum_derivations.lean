-- Prove2me | Theorems.hex_eb.hex_7b.Thm_Formalism_MainNotions_LemmaBAlt_gl_action_eq_sum_derivations
-- name    : Formalism.MainNotions.LemmaBAlt.gl_action_eq_sum_derivations
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:22:51.992215+00:00
-- url     : https://prove2.me/theorems/eb7b8d68-4e19-5ad7-aaec-6f1fa5b8c86d
-- title:
--   Lemma BAlt: gl action eq sum derivations
-- statement:
--   The Lemma BAlt construction uses the gl action eq sum derivations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L305-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L305-L313

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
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
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ}
open Classical

theorem Formalism.MainNotions.LemmaBAlt.gl_action_eq_sum_derivations (LL : Letters ι) (S : Set ι) (a b : Fin n) :
    glAct R LL S a b = ∑ l ∈ Finset.univ.filter (· ∈ S),
      dividedPowerDerivation (dividedPowerSign R LL) (dividedPowerSource LL a b) (dividedPowerTarget LL a b) l := by sorry
