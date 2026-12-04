-- Prove2me | Theorems.hex_ea.hex_fe.Thm_Formalism_L2_SG_Pf_NcReal_JX_hJ_sum_r
-- name    : Formalism.L2.SG.Pf.NcReal.JX.hJ_sum_r
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:53:46.312143+00:00
-- url     : https://prove2.me/theorems/eafecae9-a52a-5fe2-a00a-35299d79d695
-- title:
--   JX: h J sum r
-- statement:
--   The JX construction uses the h J sum r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXSig.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXSig.lean#L34-L36

import Mathlib
import Definitions.hex_6a.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealPf
import Definitions.hex_b4.hex_2d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalJacobianOfDoubleCoset
import Definitions.hex_b6.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXSig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.WFL Formalism.QuantumDeterminants Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
variable {n : ℕ}

theorem Formalism.L2.SG.Pf.NcReal.JX.hJ_sum_r {ι : Type*} [Fintype ι] (ε : Fin n → Bool) (y : ι → ℂ) (v : ι → Fin n → ℂ) (w : Fin n → ℂ) :
    hJ ε w (∑ j, y j • v j) = ∑ j, y j * hJ ε w (v j) := by sorry
