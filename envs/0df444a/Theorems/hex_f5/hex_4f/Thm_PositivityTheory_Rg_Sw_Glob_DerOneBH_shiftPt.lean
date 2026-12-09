-- Prove2me | Theorems.hex_f5.hex_4f.Thm_PositivityTheory_Rg_Sw_Glob_DerOneBH_shiftPt
-- name    : PositivityTheory.Rg.Sw.Glob.DerOneBH.shiftPt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T06:52:02.214669+00:00
-- url     : https://prove2.me/theorems/f54ff303-ae65-590e-a60c-f06767554a58
-- title:
--   Der One BH: shift Pt
-- statement:
--   The Der One BH construction uses the shift Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DerOneB.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DerOneB.lean#L26-L28

import Definitions.hex_2c.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DerOneSt
import Definitions.hex_18.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DerOneAbs
import Definitions.hex_15.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SecondOnCommonRangeOfSecond
import Definitions.hex_2d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaIntegralTranslateSmul
import Definitions.hex_99.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MeanPairingLieDerivativeAntisymm
import Definitions.hex_bf.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegrableStandardPairThetaWeilRangeStatement
import Definitions.hex_14.hex_18.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DerOneB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.DerOneBH
variable {D : D7} {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.DerOneBH.shiftPt (V : HSp D) (x k : GA D V) (y : Mx D V.rank n) :
    HMul.hMul (mt V (x * k⁻¹)⁻¹) y = HMul.hMul (mt V k) (HMul.hMul (mt V x⁻¹) y) := by sorry
