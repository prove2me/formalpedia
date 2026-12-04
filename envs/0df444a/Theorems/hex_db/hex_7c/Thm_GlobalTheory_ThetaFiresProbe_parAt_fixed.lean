-- Prove2me | Theorems.hex_db.hex_7c.Thm_GlobalTheory_ThetaFiresProbe_parAt_fixed
-- name    : GlobalTheory.ThetaFiresProbe.parAt_fixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:41:03.175345+00:00
-- url     : https://prove2.me/theorems/db7c2252-1f99-54cc-bf4e-271884a1db6c
-- title:
--   Theta Fires Probe: par At fixed
-- statement:
--   The Theta Fires Probe construction uses the par At fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/OneLeAPlLast.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/OneLeAPlLast.lean#L55-L59

import Mathlib
import Definitions.hex_fc.hex_fe.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ThetaKernelFiring
import Definitions.hex_f9.hex_96.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OneLeAPlLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.ThetaFiresProbe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.ThetaFiresProbe.parAt_fixed (W : HSp D) (ρ : D.what₂.Tau) :
    parAt W D.what₂.embLL ρ = Formalism.L2.NTheta.holPar _ _ (Formalism.L2.NTheta.wtOf D W ρ) := by sorry
