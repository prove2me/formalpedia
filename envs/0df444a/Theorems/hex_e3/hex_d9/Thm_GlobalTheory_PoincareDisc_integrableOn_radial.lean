-- Prove2me | Theorems.hex_e3.hex_d9.Thm_GlobalTheory_PoincareDisc_integrableOn_radial
-- name    : GlobalTheory.PoincareDisc.integrableOn_radial
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:51:44.722709+00:00
-- url     : https://prove2.me/theorems/e3d9ac20-0b7b-438f-93f2-b9016a4d4cff
-- title:
--   Poincare Disc: integrable On radial
-- statement:
--   The Poincare Disc construction uses the integrable On radial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogSingularIntegrableDisc.lean#L11-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogSingularIntegrableDisc.lean#L11-L37

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_8f.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogSingularIntegrableDisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.PoincareDisc
open Real Set Filter Topology
open scoped ENNReal

theorem GlobalTheory.PoincareDisc.integrableOn_radial {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IntegrableOn (fun s : ℝ => 1 / (s * Real.log s ^ 2)) (Ioc 0 r) := by sorry
