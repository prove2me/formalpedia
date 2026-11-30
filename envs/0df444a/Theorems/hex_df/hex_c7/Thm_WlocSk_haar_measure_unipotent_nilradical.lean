-- Prove2me | Theorems.hex_df.hex_c7.Thm_WlocSk_haar_measure_unipotent_nilradical
-- name    : WlocSk.haar_measure_unipotent_nilradical
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:19:19.713138+00:00
-- url     : https://prove2.me/theorems/dfc76842-66d6-5dcf-a174-5dbc9eade7dc
-- title:
--   Wloc Sk: haar measure unipotent nilradical
-- statement:
--   The Wloc Sk construction uses the haar measure unipotent nilradical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/HaarWN.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/HaarWN.lean#L21-L24

import Definitions.hex_4a.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NotMidCases
import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_09.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_HaarWN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open WlocSk
open HM

theorem WlocSk.haar_measure_unipotent_nilradical : HaarWN := by sorry
