-- Prove2me | Theorems.hex_f3.hex_8b.Thm_GlobalTheory_AdForm_RamCont_pf_inv_mul_mem
-- name    : GlobalTheory.AdForm.RamCont.pf_inv_mul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:18:32.407422+00:00
-- url     : https://prove2.me/theorems/f38b6765-bbf1-5ecd-a3e4-53b47aa7a0ad
-- title:
--   Ram Cont: pf inv mul mem
-- statement:
--   The Ram Cont construction uses the pf inv mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TupleColumnScalarAdelicFormContinuous.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TupleColumnScalarAdelicFormContinuous.lean#L43-L49

import Mathlib
import Definitions.hex_e3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TwTransAlt
import Definitions.hex_47.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ScalarFormsOnChartsOfTrueColumnTupleStatement
import Definitions.hex_f3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartLevelsRepsRepresentUnitaryDoubleCosetsStatement
import Definitions.hex_7a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousChartLevelCharactersAdelicTupleStatement
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousFinGL
import Definitions.hex_9c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealCentreActsByCharacterOnIsotypicSlices
import Definitions.hex_67.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqBase
import Definitions.hex_7c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TupleColumnScalarAdelicFormContinuous
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2a.hex_be.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_pf
import Theorems.hex_33.hex_f4.Thm_Formalism_FourierDecayAlt_P_Mx7_pf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SeeSaw GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.Unf GlobalTheory.Grow GlobalTheory.FinPl ValuativeRel IsLocalRing GlobalTheory.AdForm
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.RamCont
variable {D : D7}

theorem GlobalTheory.AdForm.RamCont.pf_inv_mul_mem (V : HSp D) (g : GA D V) : (GlobalTheory.AdForm.RdLaw.pf V g)⁻¹ * g ∈ GinfC V := by sorry
