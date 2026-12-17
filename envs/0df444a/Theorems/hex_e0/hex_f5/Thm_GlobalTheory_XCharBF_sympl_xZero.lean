-- Prove2me | Theorems.hex_e0.hex_f5.Thm_GlobalTheory_XCharBF_sympl_xZero
-- name    : GlobalTheory.XCharBF.sympl_xZero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:42:44.053602+00:00
-- url     : https://prove2.me/theorems/e0f5f04a-5a13-5cf5-8439-338ab6bd39e4
-- title:
--   XChar BF: sympl x Zero
-- statement:
--   The XChar BF construction uses the sympl x Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BasePointCharacterTrivialOnDepthLattice.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BasePointCharacterTrivialOnDepthLattice.lean#L23-L33

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_d5.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TmulMemComplId
import Definitions.hex_87.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicTraceCharDifferentGenConjIdealCompletionAlStatement
import Definitions.hex_a4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepDiagonalCoordinatesMemComplementIdealStatement
import Definitions.hex_96.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompletedDiagonalCoordinateMemCompletionConjAAStatement
import Definitions.hex_28.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ComplementaryIdealMembershipCriterionStatement
import Definitions.hex_f7.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BasePointCharacterTrivialOnDepthLattice
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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
open GlobalTheory.XCharBF
noncomputable section
open GlobalTheory GlobalTheory.XCharBF
variable {D : D7}

theorem GlobalTheory.XCharBF.sympl_xZero {V V₀ W W₀ : HSp D} {ρ : ℕ} (dB : HypDec V V₀ ρ) (dJ : HypDec W W₀ ρ) (u : Mx D W.rank V.rank) :
    symplO V W (dB.extX W dJ.jX) (dB.extY W (u ⬝ dB.jY)) =
      Algebra.trace (AF D.host.F) (AE D) (incA D D.host.xi0 * cA D ((dJ.pY ⬝ u ⬝ dB.jY).trace)) := by sorry
