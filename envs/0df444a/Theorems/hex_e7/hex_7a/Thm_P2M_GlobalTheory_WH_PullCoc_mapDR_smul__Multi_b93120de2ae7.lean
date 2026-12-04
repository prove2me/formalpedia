-- Prove2me | Theorems.hex_e7.hex_7a.Thm_P2M_GlobalTheory_WH_PullCoc_mapDR_smul__Multi_b93120de2ae7
-- name    : P2M_GlobalTheory_WH_PullCoc_mapDR_smul__Multi_b93120de2ae7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:51:09.603489+00:00
-- url     : https://prove2.me/theorems/e77a802a-2a1c-579e-9434-6bc3b09bd859
-- title:
--   P2 M Global Theory WH Pull Coc map DR smul  Multi b93120de2ae7: P2 M Global Theory WH Pull Coc map DR smul  Multi b93120de2ae7
-- statement:
--   The P2 M Global Theory WH Pull Coc map DR smul  Multi b93120de2ae7 construction uses the P2 M Global Theory WH Pull Coc map DR smul  Multi b93120de2ae7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L71-L77

import Mathlib
import Definitions.hex_1d.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCanFam
import Definitions.hex_5d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler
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
open GlobalTheory.WH GlobalTheory.PD GlobalTheory.W1 GlobalTheory.CechDR KaehlerDifferential
open scoped TensorProduct
open GlobalTheory GlobalTheory.WH GlobalTheory.WH.PullCoc
variable {K K' : Type} [Field K] [Field K'] [Algebra ℂ K] [Algebra ℂ K']

theorem P2M_GlobalTheory_WH_PullCoc_mapDR_smul__Multi_b93120de2ae7 {L : Type} [Field L] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L] (b : K) (q : ℕ) (v : Fin q → K) :
    mapDR ℂ K L (b • ExteriorAlgebra.ιMulti K q fun j => D ℂ K (v j)) =
      algebraMap K L b • ExteriorAlgebra.ιMulti L q fun j => D ℂ L (algebraMap K L (v j)) := by sorry

alias «GlobalTheory».«WH».«PullCoc».«mapDR_smul_ιMulti» := P2M_GlobalTheory_WH_PullCoc_mapDR_smul__Multi_b93120de2ae7
