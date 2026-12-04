-- Prove2me | Theorems.hex_f9.hex_12.Thm_Formalism_L2_SG_Pf_BlockPermutation_conj_apply
-- name    : Formalism.L2.SG.Pf.BlockPermutation.conj_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:09:21.420236+00:00
-- url     : https://prove2.me/theorems/f9123deb-1d85-5ddb-9fd2-e431681e3ced
-- title:
--   Block Permutation: conj apply
-- statement:
--   The Block Permutation construction uses the conj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabIntPfStG.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabIntPfStG.lean#L40-L45

import Mathlib
import Definitions.hex_1d.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LtOfBlkOfLt
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d6.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfStG
import Theorems.hex_88.hex_00.Thm_Formalism_DoubleCosetMeasures_P_Phase_conj_apply
import Theorems.hex_62.hex_71.Thm_Formalism_MainNotions_S_Pv_Frames_conj_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BlockPermutation
open Formalism.MainNotions.S Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj Matrix
variable {K : Type*} [Field K] {N : ℕ} (p : Point K N)

theorem Formalism.L2.SG.Pf.BlockPermutation.conj_apply (M : Matrix (Fin N) (Fin N) K) (a b : Fin N) :
    ((ptMat p)⁻¹ * M * ptMat p) a b = (cv p a)⁻¹ * M (pinv p a) (pinv p b) * cv p b := by sorry
