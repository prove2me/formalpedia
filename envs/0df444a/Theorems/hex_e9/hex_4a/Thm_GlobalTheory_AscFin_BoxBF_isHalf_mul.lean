-- Prove2me | Theorems.hex_e9.hex_4a.Thm_GlobalTheory_AscFin_BoxBF_isHalf_mul
-- name    : GlobalTheory.AscFin.BoxBF.isHalf_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T23:39:54.070511+00:00
-- url     : https://prove2.me/theorems/e94ac2f0-5d98-5be8-b255-3393a54d7247
-- title:
--   Box BF: is Half mul
-- statement:
--   The Box BF construction uses the is Half mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BoxDepthDataMulLineVacuaBesselLevel.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BoxDepthDataMulLineVacuaBesselLevel.lean#L16-L19

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_91.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepCoreComponentMemDepthLatticeGridCoreStatement
import Definitions.hex_2d.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepLineComponentEqKappaLatticePointStatement
import Definitions.hex_05.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinkedLineHomTransportLatticeVacuaStatement
import Definitions.hex_23.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BoxDepthDataMulLineVacuaBesselLevel
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ff.hex_4b.Thm_GlobalTheory_AscInh_isHalf_mul
import Theorems.hex_3e.hex_d6.Thm_GlobalTheory_HalfAverage_isHalf_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.BoxBF

theorem GlobalTheory.AscFin.BoxBF.isHalf_mul {D : D7} {m n k : ℕ} {e : AE D} {u : Mx D m n} (h : IsHalf e u) (M : Mx D n k) : IsHalf e (u ⬝ M) := by sorry
