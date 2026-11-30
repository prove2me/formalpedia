-- Prove2me | Theorems.hex_e6.hex_45.Thm_LateralTheory_CohomologicalPurity_LeafPurProj_of
-- name    : LateralTheory.CohomologicalPurity.LeafPurProj_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:44:27.005554+00:00
-- url     : https://prove2.me/theorems/e645cd0f-2a9b-56e6-9b88-11bcb6bce2d9
-- title:
--   Cohomological Purity: Leaf Pur Proj of
-- statement:
--   The Cohomological Purity construction uses the Leaf Pur Proj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurProjPf.lean#L65-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurProjPf.lean#L65-L85

import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
import Definitions.hex_3d.hex_b1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafActNatPf
import Definitions.hex_bb.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurProjPf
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
open LateralTheory LateralTheory.CohomologicalPurity
open PurPf PurProjPf

theorem LateralTheory.CohomologicalPurity.LeafPurProj_of : EtalePurityProjection := by sorry
