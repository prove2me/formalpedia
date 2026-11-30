-- Prove2me | Theorems.hex_ed.hex_f5.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthOneTwo_expand
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthOneTwo.expand
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:18:53.56666+00:00
-- url     : https://prove2.me/theorems/edf5337f-9f65-5ee5-87d3-40f2a5c72cb0
-- title:
--   Arc Length One Two: expand
-- statement:
--   The Arc Length One Two construction uses the expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ContentStep.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ContentStep.lean#L20-L27

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_6b.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RingDataOfCaseAOfP9
import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Definitions.hex_da.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FormalSeriesValueAtTwoPointsGenericPoints
import Definitions.hex_e1.hex_78.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ContentStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthOneTwo
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthOneTwo.expand (l a : ℕ) {P Q w ε : O⟦X⟧} (hP : P = C (l : O) * ε + w * Q ^ l) (x : O) :
    C x * (w * Q ^ l) ^ a =
      ∑ i ∈ Finset.range (a + 1), (-ε) ^ (a - i) * C (x * ((a.choose i : O) * (l : O) ^ (a - i))) * P ^ i := by sorry
