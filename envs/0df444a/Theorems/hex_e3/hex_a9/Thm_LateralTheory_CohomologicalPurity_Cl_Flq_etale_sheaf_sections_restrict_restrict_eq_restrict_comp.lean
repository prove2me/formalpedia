-- Prove2me | Theorems.hex_e3.hex_a9.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_etale_sheaf_sections_restrict_restrict_eq_restrict_comp
-- name    : LateralTheory.CohomologicalPurity.Cl.Flq.etale_sheaf_sections_restrict_restrict_eq_restrict_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:38:48.786044+00:00
-- url     : https://prove2.me/theorems/e3a9f6f1-dfb6-56e9-bc74-1c91f3eba299
-- title:
--   Flq: etale sheaf sections restrict restrict eq restrict comp
-- statement:
--   The Flq construction uses the etale sheaf sections restrict restrict eq restrict comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTopPf.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTopPf.lean#L8-L11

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

theorem LateralTheory.CohomologicalPurity.Cl.Flq.etale_sheaf_sections_restrict_restrict_eq_restrict_comp {R : Type} [CommRing R] {F : Shv R} {Y Z W : Scheme.{0}} (f : Y ⟶ Z) (g : Z ⟶ W) (a : Sec F W) :
    Sec.res f (Sec.res g a) = Sec.res (f ≫ g) a := by sorry
