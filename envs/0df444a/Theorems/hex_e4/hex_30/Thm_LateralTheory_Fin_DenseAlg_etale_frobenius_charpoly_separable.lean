-- Prove2me | Theorems.hex_e4.hex_30.Thm_LateralTheory_Fin_DenseAlg_etale_frobenius_charpoly_separable
-- name    : LateralTheory.Fin.DenseAlg.etale_frobenius_charpoly_separable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:52:12.756358+00:00
-- url     : https://prove2.me/theorems/e430e827-7aef-5724-af4d-d09c89fe5da2
-- title:
--   Dense Alg: etale frobenius charpoly separable
-- statement:
--   The Dense Alg construction uses the etale frobenius charpoly separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinDenseAlg.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinDenseAlg.lean#L8-L9

import Definitions.hex_07.hex_50.Def_Development_EtaleCohomology_DivisorCycles_ChainPf
import Definitions.hex_a5.hex_8d.Def_Development_EtaleCohomology_DivisorCycles_SepPolyProof
import Definitions.hex_ba.hex_6c.Def_Development_EtaleCohomology_DivisorCycles_DenseAlg2
import Definitions.hex_e4.hex_01.Def_Development_EtaleCohomology_DivisorCycles_FinDenseAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.DenseAlg

theorem LateralTheory.Fin.DenseAlg.etale_frobenius_charpoly_separable : LateralTheory.DivDb.SepPoly := by sorry
