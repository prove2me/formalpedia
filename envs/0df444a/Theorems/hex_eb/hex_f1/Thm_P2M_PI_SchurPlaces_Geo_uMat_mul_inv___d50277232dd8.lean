-- Prove2me | Theorems.hex_eb.hex_f1.Thm_P2M_PI_SchurPlaces_Geo_uMat_mul_inv___d50277232dd8
-- name    : P2M_PI_SchurPlaces_Geo_uMat_mul_inv___d50277232dd8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:46:07.738913+00:00
-- url     : https://prove2.me/theorems/ebf12442-b2b0-58b9-9500-3b3a7ede884c
-- title:
--   P2 M PI Schur Places Geo u Mat mul inv   d50277232dd8: P2 M PI Schur Places Geo u Mat mul inv   d50277232dd8
-- statement:
--   The P2 M PI Schur Places Geo u Mat mul inv   d50277232dd8 construction uses the P2 M PI Schur Places Geo u Mat mul inv   d50277232dd8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SubOneMulVecFix.lean#L196-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SubOneMulVecFix.lean#L196-L197

import Mathlib
import Definitions.hex_a9.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurCoreA
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_90.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SmatUnitary
import Definitions.hex_d7.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClmEqZeroOfSpan
import Definitions.hex_b9.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SubOneMulVecFix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.Pf.UkEmb
open PI PI.SchurPlaces PI.SchurPlaces.Geo
open PI.SchurPlaces Formalism.L2.SG.KappaOffDiagonal
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_PI_SchurPlaces_Geo_uMat_mul_inv___d50277232dd8 {n : ℕ} {ε : Fin n → Bool} (a : Formalism.REAL.UJ ε) : uMat a * uMat a⁻¹ = 1 := by sorry

alias «PI».«SchurPlaces».«Geo».«uMat_mul_inv''» := P2M_PI_SchurPlaces_Geo_uMat_mul_inv___d50277232dd8
