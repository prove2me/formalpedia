-- Prove2me | Theorems.hex_fd.hex_4c.Thm_Formalism_L2_SG_RealConjugatorData_uMat_mul_inv
-- name    : Formalism.L2.SG.RealConjugatorData.uMat_mul_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:45:28.942099+00:00
-- url     : https://prove2.me/theorems/fd4c3b0b-e6fc-5b85-88eb-0be21560a8d5
-- title:
--   Real Conjugator Data: u Mat mul inv
-- statement:
--   The Real Conjugator Data construction uses the u Mat mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RealConjugatorData.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RealConjugatorData.lean#L28-L32

import Definitions.hex_7e.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RootCoordinatesIndex
import Definitions.hex_7b.hex_52.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealConjugatorData
import Theorems.hex_a4.hex_64.Thm_Formalism_L2_SG_Pf_WuDec_uMat_mul_inv
import Theorems.hex_b1.hex_83.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_NH_uMat_mul_inv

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
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealConjugatorData
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.RealConjugatorData.uMat_mul_inv {n : ℕ} {ε : Fin n → Bool} (g : Formalism.REAL.UJ ε) : uMat g * (uMat g)⁻¹ = 1 := by sorry
