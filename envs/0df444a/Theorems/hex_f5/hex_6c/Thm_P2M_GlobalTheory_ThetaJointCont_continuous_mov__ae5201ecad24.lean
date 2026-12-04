-- Prove2me | Theorems.hex_f5.hex_6c.Thm_P2M_GlobalTheory_ThetaJointCont_continuous_mov__ae5201ecad24
-- name    : P2M_GlobalTheory_ThetaJointCont_continuous_mov__ae5201ecad24
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:27:49.265238+00:00
-- url     : https://prove2.me/theorems/f56ca9d8-6cc2-5b71-bce4-16a55b525646
-- title:
--   P2 M Global Theory Theta Joint Cont continuous mov  ae5201ecad24: P2 M Global Theory Theta Joint Cont continuous mov  ae5201ecad24
-- statement:
--   The P2 M Global Theory Theta Joint Cont continuous mov  ae5201ecad24 construction uses the P2 M Global Theory Theta Joint Cont continuous mov  ae5201ecad24 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeilRepresentationContinuous.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeilRepresentationContinuous.lean#L59-L67

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralCompactLe
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_12.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOrientedWeilDatumOfAdelicWeilRepTheta
import Definitions.hex_a5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsWeilOnSwap
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilRepresentationContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology
open GlobalTheory GlobalTheory.ThetaJointCont
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis GlobalTheory.ThetaGrowth
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {χS χT : (Formalism.L2.Theta.AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}

theorem P2M_GlobalTheory_ThetaJointCont_continuous_mov__ae5201ecad24 (hθ : IsInfFam θ) :
    Continuous fun z : (GA D S × GA D T) × RW T S => mov θ z.1.1⁻¹ z.1.2⁻¹ z.2 := by sorry

alias «GlobalTheory».«ThetaJointCont».«continuous_mov₂» := P2M_GlobalTheory_ThetaJointCont_continuous_mov__ae5201ecad24
