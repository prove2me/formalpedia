-- Prove2me | Theorems.hex_e6.hex_62.Thm_LateralTheory_CohomologicalPurity_cok_zero
-- name    : LateralTheory.CohomologicalPurity.cok_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:50:17.044363+00:00
-- url     : https://prove2.me/theorems/e6620612-36f7-5a76-a246-6fd55a3a0d5c
-- title:
--   Cohomological Purity: cok zero
-- statement:
--   The Cohomological Purity construction uses the cok zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcDegPf.lean#L120-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcDegPf.lean#L120-L121

import Definitions.hex_8a.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcFormalPf
import Definitions.hex_d8.hex_3d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcDegPf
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
variable (R : Type) [CommRing R]

theorem LateralTheory.CohomologicalPurity.cok_zero {A B : Cx R} (g : A ⟶ B) (j : ℤ) (hB : IsZero (B.X j)) : IsZero ((cokernel g).X j) := by sorry
