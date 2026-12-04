-- Prove2me | Theorems.hex_f9.hex_5c.Thm_P2M_Formalism_L2_SG_RealConjugatorData_uMat_inv__be0dc0ac691f
-- name    : P2M_Formalism_L2_SG_RealConjugatorData_uMat_inv__be0dc0ac691f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:49:45.70449+00:00
-- url     : https://prove2.me/theorems/f95c3e81-e355-5fe3-859e-7e007c530963
-- title:
--   P2 M Formalism L2 SG Real Conjugator Data u Mat inv  be0dc0ac691f: P2 M Formalism L2 SG Real Conjugator Data u Mat inv  be0dc0ac691f
-- statement:
--   The P2 M Formalism L2 SG Real Conjugator Data u Mat inv  be0dc0ac691f construction uses the P2 M Formalism L2 SG Real Conjugator Data u Mat inv  be0dc0ac691f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RealConjugatorData.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RealConjugatorData.lean#L23-L26

import Definitions.hex_7e.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RootCoordinatesIndex
import Definitions.hex_7b.hex_52.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealConjugatorData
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

theorem P2M_Formalism_L2_SG_RealConjugatorData_uMat_inv__be0dc0ac691f {n : ℕ} {ε : Fin n → Bool} (g : Formalism.REAL.UJ ε) : uMat g⁻¹ = (uMat g)⁻¹ := by sorry

alias «Formalism».«L2».«SG».«RealConjugatorData».«uMat_inv'» := P2M_Formalism_L2_SG_RealConjugatorData_uMat_inv__be0dc0ac691f
