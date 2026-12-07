-- Prove2me | Theorems.hex_f6.hex_3f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_QuasiFamilyPeriods_PeriodLink_quasi
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.QuasiFamilyPeriods.PeriodLink.quasi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:00:51.331734+00:00
-- url     : https://prove2.me/theorems/f63f7749-8dbe-544b-9cb5-fc09414b6567
-- title:
--   Period Link: quasi
-- statement:
--   The Period Link construction uses the quasi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelEisenstein/QuasiFamilyPeriods.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelEisenstein/QuasiFamilyPeriods.lean#L64-L66

import Mathlib
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsThetaFam
import Definitions.hex_cd.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_QuasiFamilyPeriods
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.QuasiFamilyPeriods
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {ρ : ℕ} {B : BesLev D ρ} {J : JacLev D ρ}
  {L' : HSp D} {ζ' : Fin L'.rank → D.host.E}

theorem GlobalTheory.IndefiniteRowSideFullHecke.QuasiFamilyPeriods.PeriodLink.quasi (H : PeriodLink D) : PeriodLinkQuasi D := by sorry
