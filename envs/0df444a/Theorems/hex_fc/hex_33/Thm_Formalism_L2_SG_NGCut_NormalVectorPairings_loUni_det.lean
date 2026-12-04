-- Prove2me | Theorems.hex_fc.hex_33.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_loUni_det
-- name    : Formalism.L2.SG.NGCut.NormalVectorPairings.loUni_det
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:56:43.279633+00:00
-- url     : https://prove2.me/theorems/fc33e20f-8dc5-525b-bd49-3379a4457162
-- title:
--   Normal Vector Pairings: lo Uni det
-- statement:
--   The Normal Vector Pairings construction uses the lo Uni det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FlagOfUpUni.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FlagOfUpUni.lean#L55-L59

import Mathlib
import Definitions.hex_cd.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LemmaG3OfCoefficients
import Definitions.hex_ca.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FlagOfUpUni
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det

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
open Module Matrix
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
variable {K : Type*} [Field K] {N : ℕ}

theorem Formalism.L2.SG.NGCut.NormalVectorPairings.loUni_det {A : Matrix (Fin N) (Fin N) K} (h : IsLoUni A) : A.det = 1 := by sorry
