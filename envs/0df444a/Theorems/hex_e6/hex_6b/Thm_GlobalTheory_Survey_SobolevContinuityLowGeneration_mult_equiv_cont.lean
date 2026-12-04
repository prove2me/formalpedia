-- Prove2me | Theorems.hex_e6.hex_6b.Thm_GlobalTheory_Survey_SobolevContinuityLowGeneration_mult_equiv_cont
-- name    : GlobalTheory.Survey.SobolevContinuityLowGeneration.mult_equiv_cont
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:28:57.897325+00:00
-- url     : https://prove2.me/theorems/e66be4eb-bfda-516e-b17e-ad9f54429b17
-- title:
--   Sobolev Continuity Low Generation: mult equiv cont
-- statement:
--   The Sobolev Continuity Low Generation construction uses the mult equiv cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/SobolevContinuityLowGeneration.lean#L50-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/SobolevContinuityLowGeneration.lean#L50-L68

import Mathlib
import Definitions.hex_47.hex_ef.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ResidueInjectivityAt
import Definitions.hex_97.hex_25.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_SobolevContinuityLowGeneration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.SobolevContinuityLowGeneration
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
open Classical

theorem GlobalTheory.Survey.SobolevContinuityLowGeneration.mult_equiv_cont {θ} {M : DSModel V S} {J χ} {U : MMap M} (hU : U ∈ Mult θ M J χ) :
    (∀ τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), ∀ (v : M.Vec) (w : M.sm τ),
      (w : M.H τ) = M.rep τ g (v τ) → U (Function.update v τ w) = rTr V (atTau θ V τ g) (U v)) ∧
    ∀ τ (v : M.Vec) (x : GA D V), ∃ ℓ : M.H τ →ₗ[ℂ] ℂ, Sobolev₂ (lieAt V τ) (M.rep τ) ℓ ∧
      ∀ w : M.sm τ, ℓ w = U (Function.update v τ w) x := by sorry
