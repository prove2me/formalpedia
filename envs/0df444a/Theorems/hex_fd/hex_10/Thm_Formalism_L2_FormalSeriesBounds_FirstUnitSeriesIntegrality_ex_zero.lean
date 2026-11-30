-- Prove2me | Theorems.hex_fd.hex_10.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_ex_zero
-- name    : Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.ex_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:31:13.904049+00:00
-- url     : https://prove2.me/theorems/fd10700d-40e1-43df-a436-6c5a623bf2b0
-- title:
--   First Unit Series Integrality: ex zero
-- statement:
--   The First Unit Series Integrality construction uses the ex zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L57-L61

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

theorem Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.ex_zero {σ : Type} : ex (0 : MvPowerSeries σ C) = 1 := by sorry
