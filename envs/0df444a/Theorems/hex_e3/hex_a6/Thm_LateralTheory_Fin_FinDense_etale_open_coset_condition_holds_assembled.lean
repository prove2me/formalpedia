-- Prove2me | Theorems.hex_e3.hex_a6.Thm_LateralTheory_Fin_FinDense_etale_open_coset_condition_holds_assembled
-- name    : LateralTheory.Fin.FinDense.etale_open_coset_condition_holds_assembled
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:52:37.490993+00:00
-- url     : https://prove2.me/theorems/e3a6e6cd-83b1-53fb-9f71-fcb76c112b43
-- title:
--   Fin Dense: etale open coset condition holds assembled
-- statement:
--   The Fin Dense construction uses the etale open coset condition holds assembled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinFinDense.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinFinDense.lean#L11-L12

import Definitions.hex_a5.hex_8d.Def_Development_EtaleCohomology_DivisorCycles_SepPolyProof
import Definitions.hex_07.hex_50.Def_Development_EtaleCohomology_DivisorCycles_ChainPf
import Definitions.hex_70.hex_dd.Def_Development_EtaleCohomology_DivisorCycles_OpenCosetPf
import Definitions.hex_67.hex_e4.Def_Development_EtaleCohomology_DivisorCycles_FinDensePf
import Definitions.hex_cf.hex_39.Def_Development_EtaleCohomology_DivisorCycles_FinFinDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.FinDense

theorem LateralTheory.Fin.FinDense.etale_open_coset_condition_holds_assembled : LateralTheory.DivDb.OpenCoset := by sorry
