-- Prove2me | Theorems.hex_ef.hex_cd.Thm_LateralTheory_CohomologicalPurity_LeafLevelPf_chn_eq
-- name    : LateralTheory.CohomologicalPurity.LeafLevelPf.chn_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:40:22.472187+00:00
-- url     : https://prove2.me/theorems/efcd9164-97c7-5989-a330-6b3d7b20d731
-- title:
--   Leaf Level Pf: chn eq
-- statement:
--   The Leaf Level Pf construction uses the chn eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLevelPf.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLevelPf.lean#L14-L26

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_21.hex_ff.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLevelPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafLevelPf
open LateralTheory.CohomologicalPurity.TubeCut
variable {J : Type} [SmallCategory J]

theorem LateralTheory.CohomologicalPurity.LeafLevelPf.chn_eq (D : J ⥤ PSh) (n : SimplexCategoryᵒᵖ) (U : Scheme.{0}ᵒᵖ) (x : ((hoc D).obj n).obj U) :
    (inj D n (chn x ⋙ CategoryOfElements.π _)).app U (chn x |>.obj 0).2 = x := by sorry
