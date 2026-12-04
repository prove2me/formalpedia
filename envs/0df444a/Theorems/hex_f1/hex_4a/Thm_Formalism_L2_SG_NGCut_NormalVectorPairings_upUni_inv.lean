-- Prove2me | Theorems.hex_f1.hex_4a.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_upUni_inv
-- name    : Formalism.L2.SG.NGCut.NormalVectorPairings.upUni_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:57:49.903597+00:00
-- url     : https://prove2.me/theorems/f14a6f3a-8863-51aa-9bda-1385e2cc047a
-- title:
--   Normal Vector Pairings: up Uni inv
-- statement:
--   The Normal Vector Pairings construction uses the up Uni inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FlagOfUpUni.lean#L61-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FlagOfUpUni.lean#L61-L76

import Mathlib
import Definitions.hex_cd.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LemmaG3OfCoefficients
import Definitions.hex_ca.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FlagOfUpUni
import Theorems.hex_88.hex_6d.Thm_Formalism_FourierDecayAlt_P_K_upUni_inv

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

theorem Formalism.L2.SG.NGCut.NormalVectorPairings.upUni_inv {A : Matrix (Fin N) (Fin N) K} (h : IsUpUni A) : IsUpUni A⁻¹ := by sorry
