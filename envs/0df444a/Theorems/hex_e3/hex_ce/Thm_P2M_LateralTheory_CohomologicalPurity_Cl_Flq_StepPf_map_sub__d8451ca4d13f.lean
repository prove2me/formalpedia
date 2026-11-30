-- Prove2me | Theorems.hex_e3.hex_ce.Thm_P2M_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_map_sub__d8451ca4d13f
-- name    : P2M_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_map_sub__d8451ca4d13f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:41:00.840298+00:00
-- url     : https://prove2.me/theorems/e3ce893c-42ba-55c5-b2a9-e6fffabe0f45
-- title:
--   P2 M Lateral Theory Cohomological Purity Cl Flq Step Pf map sub  d8451ca4d13f: P2 M Lateral Theory Cohomological Purity Cl Flq Step Pf map sub  d8451ca4d13f
-- statement:
--   The P2 M Lateral Theory Cohomological Purity Cl Flq Step Pf map sub  d8451ca4d13f construction uses the P2 M Lateral Theory Cohomological Purity Cl Flq Step Pf map sub  d8451ca4d13f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L20-L21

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
variable {R : Type} [CommRing R]

theorem P2M_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_map_sub__d8451ca4d13f {F G : Shv R} (φ : F ⟶ G) {A : Scheme.{0}} (x y : Sec F A) :
    Sec.map φ (x - y) = Sec.map φ x - Sec.map φ y := by sorry

alias «LateralTheory».«CohomologicalPurity».«Cl».«Flq».«StepPf».«map_sub'» := P2M_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_map_sub__d8451ca4d13f
