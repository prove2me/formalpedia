-- Prove2me | Theorems.hex_e5.hex_65.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_DESC
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.DESC
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:27:44.432263+00:00
-- url     : https://prove2.me/theorems/e5657799-394e-435a-940f-0df09c37eede
-- title:
--   Phi Data: DESC
-- statement:
--   The Phi Data construction uses the DESC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L304-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L304-L316

import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.DESC (f g : O⟦X⟧) (k : ℕ)
    (h : P.φ f ∈ Ideal.span {C ϖ ^ k, P.φ g}) : f ∈ Ideal.span {C ϖ ^ k, g} := by sorry
