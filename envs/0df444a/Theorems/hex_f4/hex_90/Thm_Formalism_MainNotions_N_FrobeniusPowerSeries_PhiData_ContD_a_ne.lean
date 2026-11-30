-- Prove2me | Theorems.hex_f4.hex_90.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_ContD_a_ne
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.ContD_a_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:27:56.850524+00:00
-- url     : https://prove2.me/theorems/f4908401-93c6-40dd-9b65-5f6ace1c427c
-- title:
--   Phi Data: Cont D a ne
-- statement:
--   The Phi Data construction uses the Cont D a ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L205-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffResidueUXPow.lean#L205-L208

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
omit hϖ

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.ContD_a_ne : (P.u * X ^ l).map (IsLocalRing.residue O) ≠ 0 := by sorry
