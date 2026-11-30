-- Prove2me | Theorems.hex_de.hex_2a.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_LeafSNext_of
-- name    : LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.LeafSNext_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:38:55.345819+00:00
-- url     : https://prove2.me/theorems/de2a2486-0578-5a84-86b9-06d9556f6a2d
-- title:
--   Step Pf: Leaf SNext of
-- statement:
--   The Step Pf construction uses the Leaf SNext of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L245-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L245-L271

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_60.hex_6a.Def_Development_EtaleCohomology_KummerTheory_GluePf
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_90.hex_82.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq LateralTheory.CohomologicalPurity.Cl.Flq.StepPf

theorem LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.LeafSNext_of : LeafSNext := by sorry
