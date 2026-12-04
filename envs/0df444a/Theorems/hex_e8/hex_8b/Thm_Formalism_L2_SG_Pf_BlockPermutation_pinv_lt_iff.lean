-- Prove2me | Theorems.hex_e8.hex_8b.Thm_Formalism_L2_SG_Pf_BlockPermutation_pinv_lt_iff
-- name    : Formalism.L2.SG.Pf.BlockPermutation.pinv_lt_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T18:16:42.245569+00:00
-- url     : https://prove2.me/theorems/e88bb1e8-a163-5cea-89b2-229fc5b250d9
-- title:
--   Block Permutation: pinv lt iff
-- statement:
--   The Block Permutation construction uses the pinv lt iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LtOfBlkOfLt.lean#L112-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LtOfBlkOfLt.lean#L112-L113

import Mathlib
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_1d.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LtOfBlkOfLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BlockPermutation
open Formalism.MainNotions.S Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj
variable {K : Type*} [Field K]
variable {N : ℕ} (p : Point K N)

theorem Formalism.L2.SG.Pf.BlockPermutation.pinv_lt_iff (a b : Fin N) (hb : blkOf p.1 a.val = blkOf p.1 b.val) : a < b ↔ pinv p b < pinv p a := by sorry
