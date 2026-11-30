-- Prove2me | Theorems.hex_f9.hex_84.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData___C_l_5b00bc40aba5
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData___C_l_5b00bc40aba5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:15:08.505637+00:00
-- url     : https://prove2.me/theorems/f984399d-7700-585e-bdd0-6a491533af83
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series Phi Data   C l 5b00bc40aba5: P2 M Formalism Main Notions N Frobenius Power Series Phi Data   C l 5b00bc40aba5
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series Phi Data   C l 5b00bc40aba5 construction uses the P2 M Formalism Main Notions N Frobenius Power Series Phi Data   C l 5b00bc40aba5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantLeRpowOfThreeLe.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantLeRpowOfThreeLe.lean#L48-L49

import Definitions.hex_39.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_P2PowMemSpanCUniformizerPowP1PowMulXPow
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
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

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData___C_l_5b00bc40aba5 : P.φ (C (l : O)) = C (l : O) := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«PhiData».«φ_C_l» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData___C_l_5b00bc40aba5
