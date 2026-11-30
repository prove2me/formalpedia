-- Prove2me | Theorems.hex_ed.hex_14.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_height_multiple_constantCoeff
-- name    : Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.height_multiple_constantCoeff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T08:26:27.553735+00:00
-- url     : https://prove2.me/theorems/ed144b4c-23b6-411c-8745-24a22b4632b1
-- title:
--   First Unit Series Integrality: height multiple constant Coeff
-- statement:
--   The First Unit Series Integrality construction uses the height multiple constant Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L187-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L187-L188

import Definitions.hex_5b.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalOfNondegenerateOfUnitSeriesIntegral
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C]
variable {dd : ℕ}
variable {V : VF C} {O : Type} [CommRing O] [StarRing O]

theorem Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.height_multiple_constantCoeff (Y : FBChart C V O dd) (n : ℕ) : constantCoeff (gg Y n) = 0 := by sorry
