-- Prove2me | Theorems.hex_e2.hex_e0.Thm_GlobalTheory_UnfLink_star_psi
-- name    : GlobalTheory.UnfLink.star_psi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:05:49.743496+00:00
-- url     : https://prove2.me/theorems/e2e02a3b-d6a9-5e46-858e-88864885b396
-- title:
--   Unf Link: star psi
-- statement:
--   The Unf Link construction uses the star psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselLevelStepFourierJacobiPeriodLink.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselLevelStepFourierJacobiPeriodLink.lean#L19-L26

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_6c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselToFourierJacobiHandedFamilyContinuousAutomStatement
import Definitions.hex_61.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiKernelEqWeilRepresentationApplyStatement
import Definitions.hex_44.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiActionsMatchThroughLinkMapStatement
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_44.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLevelStepFourierJacobiPeriodLink
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.UnfLink

theorem GlobalTheory.UnfLink.star_psi {D : D7} {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) (a : AF D.host.F) :
    star (ψ a) = ψ (-a) := by sorry
