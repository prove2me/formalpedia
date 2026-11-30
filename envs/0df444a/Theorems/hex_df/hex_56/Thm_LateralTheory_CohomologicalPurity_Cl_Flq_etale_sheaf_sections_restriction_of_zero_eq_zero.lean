-- Prove2me | Theorems.hex_df.hex_56.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_etale_sheaf_sections_restriction_of_zero_eq_zero
-- name    : LateralTheory.CohomologicalPurity.Cl.Flq.etale_sheaf_sections_restriction_of_zero_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:38:43.921671+00:00
-- url     : https://prove2.me/theorems/df566a8e-ff86-5b72-ba06-245f9e2c634c
-- title:
--   Flq: etale sheaf sections restriction of zero eq zero
-- statement:
--   The Flq construction uses the etale sheaf sections restriction of zero eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTopPf.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTopPf.lean#L13-L16

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_6b.hex_8d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTopPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq

theorem LateralTheory.CohomologicalPurity.Cl.Flq.etale_sheaf_sections_restriction_of_zero_eq_zero {R : Type} [CommRing R] {F : Shv R} {Y Z : Scheme.{0}} (f : Y ⟶ Z) :
    Sec.res f (0 : Sec F Z) = 0 := by sorry
