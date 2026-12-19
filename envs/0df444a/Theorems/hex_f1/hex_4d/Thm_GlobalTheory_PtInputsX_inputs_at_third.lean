-- Prove2me | Theorems.hex_f1.hex_4d.Thm_GlobalTheory_PtInputsX_inputs_at_third
-- name    : GlobalTheory.PtInputsX.inputs_at_third
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T07:42:40.38797+00:00
-- url     : https://prove2.me/theorems/f14de175-5305-5cd1-a83b-7547b5c4b7d1
-- title:
--   Pt Inputs X: inputs at third
-- statement:
--   The Pt Inputs X construction uses the inputs at third property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoefficientDutyInputsAllStates.lean#L17-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoefficientDutyInputsAllStates.lean#L17-L36

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_cb.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HypothesesX
import Definitions.hex_3e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EventuallyConjunctionMono
import Definitions.hex_79.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeNonzeroOfHoweUnramifiedStatement
import Definitions.hex_1a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientDutyTiedAllStatesStatement
import Definitions.hex_ba.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JointCondThird
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeDefiniteUnitaryStatement
import Definitions.hex_8d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SeriesLocalOfHypothesisStatement
import Definitions.hex_71.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleAndLamUsedAllStatesStatement
import Definitions.hex_18.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientDutyInputsAllStates
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a3.hex_13.Thm_GlobalTheory_NRows_Inputs_hypO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.IndefR.NX ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PtInputsX

theorem GlobalTheory.PtInputsX.inputs_at_third : ∀ hL : GlobalTheory.Published.LocalLanglandsGL, PrN → GlobalTheory.NRows.HypothesesX →
    AllSt fun _ _ _ _ _ _ x => ∀ l : LC hL x,
    GlobalTheory.CoefDuty.EvO l.a.A l.mt.M l.c.ch l.c.tp.tup fun D' => SumRepresentations.hypO D' → Nonempty (GlobalTheory.NRows.Inputs hL D') := by sorry
