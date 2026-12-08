-- Prove2me | Theorems.hex_f3.hex_4a.Thm_P2M_GlobalTheory_SWLagTerms_LagrangianFrames_star_dot__c92b4da1bbe7
-- name    : P2M_GlobalTheory_SWLagTerms_LagrangianFrames_star_dot__c92b4da1bbe7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T22:09:22.57349+00:00
-- url     : https://prove2.me/theorems/f34ae3a2-229f-56a0-b32f-1a7072e20f14
-- title:
--   P2 M Global Theory SWLag Terms Lagrangian Frames star dot  c92b4da1bbe7: P2 M Global Theory SWLag Terms Lagrangian Frames star dot  c92b4da1bbe7
-- statement:
--   The P2 M Global Theory SWLag Terms Lagrangian Frames star dot  c92b4da1bbe7 construction uses the P2 M Global Theory SWLag Terms Lagrangian Frames star dot  c92b4da1bbe7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDoubledLagrangianOfRationalUnitaryFrame.lean#L133-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDoubledLagrangianOfRationalUnitaryFrame.lean#L133-L136

import Mathlib
import Definitions.hex_b3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameOfFst
import Definitions.hex_81.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDoubledLagrangianOfRationalUnitaryFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open GlobalTheory.RawLift GlobalTheory.SWLagTerms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SWLagTerms GlobalTheory.SWLagTerms.LagrangianFrames
variable {D : D7}

theorem P2M_GlobalTheory_SWLagTerms_LagrangianFrames_star_dot__c92b4da1bbe7 (W : HSp D) (c : Matrix (Fin W.rank) (Fin W.rank) D.host.E) (x x' : Fin W.rank → D.host.E) :
    star (c *ᵥ x) ⬝ᵥ W.gram *ᵥ (c *ᵥ x') = star x ⬝ᵥ (cᴴ * W.gram * c) *ᵥ x' := by sorry

alias «GlobalTheory».«SWLagTerms».«LagrangianFrames».«star_dot'» := P2M_GlobalTheory_SWLagTerms_LagrangianFrames_star_dot__c92b4da1bbe7
