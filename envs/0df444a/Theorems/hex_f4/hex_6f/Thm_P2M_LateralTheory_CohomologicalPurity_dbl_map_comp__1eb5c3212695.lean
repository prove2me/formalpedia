-- Prove2me | Theorems.hex_f4.hex_6f.Thm_P2M_LateralTheory_CohomologicalPurity_dbl_map_comp__1eb5c3212695
-- name    : P2M_LateralTheory_CohomologicalPurity_dbl_map_comp__1eb5c3212695
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:28:07.945399+00:00
-- url     : https://prove2.me/theorems/f46fdca8-ba72-56bf-83f0-91c2d5594ff8
-- title:
--   P2 M Lateral Theory Cohomological Purity dbl map comp  1eb5c3212695: P2 M Lateral Theory Cohomological Purity dbl map comp  1eb5c3212695
-- statement:
--   The P2 M Lateral Theory Cohomological Purity dbl map comp  1eb5c3212695 construction uses the P2 M Lateral Theory Cohomological Purity dbl map comp  1eb5c3212695 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafIndExcPf.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafIndExcPf.lean#L32-L40

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_0b.hex_2d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExcPf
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
open LateralTheory LateralTheory.CohomologicalPurity

theorem P2M_LateralTheory_CohomologicalPurity_dbl_map_comp__1eb5c3212695 {P'' P' P : Arrow Spc} (φ : P'' ⟶ P') (ψ : P' ⟶ P) :
    dbl.map (φ ≫ ψ) = dbl.map φ ≫ dbl.map ψ := by sorry

alias «LateralTheory».«CohomologicalPurity».«dbl».«map_comp'» := P2M_LateralTheory_CohomologicalPurity_dbl_map_comp__1eb5c3212695
