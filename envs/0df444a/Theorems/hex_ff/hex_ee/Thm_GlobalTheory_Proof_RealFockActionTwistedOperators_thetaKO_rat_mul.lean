-- Prove2me | Theorems.hex_ff.hex_ee.Thm_GlobalTheory_Proof_RealFockActionTwistedOperators_thetaKO_rat_mul
-- name    : GlobalTheory.Proof.RealFockActionTwistedOperators.thetaKO_rat_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:40:39.539634+00:00
-- url     : https://prove2.me/theorems/ffeed328-d979-5754-b74c-79f756e49e6c
-- title:
--   Real Fock Action Twisted Operators: theta KO rat mul
-- statement:
--   The Real Fock Action Twisted Operators construction uses the theta KO rat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealFockAction.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealFockAction.lean#L14-L21

import Mathlib
import Definitions.hex_82.hex_7a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealActionRational
import Definitions.hex_12.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealFockAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.RealFockActionTwistedOperators
open GlobalTheory.IndefiniteRowSideFullHecke.RealActionRational

theorem GlobalTheory.Proof.RealFockActionTwistedOperators.thetaKO_rat_mul {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (hom : IsWeilDatumO ψ S T χS χT om) {f : WO S T → ℂ}
    (hf : IsThetaFunO ψ S T f) {γ : GA D S} (hγ : γ ∈ GQ S) (h : GA D S) (g : GA D T) :
    thetaKO om (γ * h) g f = thetaKO om h g f := by sorry
