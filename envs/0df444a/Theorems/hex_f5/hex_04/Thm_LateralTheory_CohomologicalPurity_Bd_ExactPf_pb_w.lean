-- Prove2me | Theorems.hex_f5.hex_04.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_pb_w
-- name    : LateralTheory.CohomologicalPurity.Bd.ExactPf.pb_w
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:35:50.906135+00:00
-- url     : https://prove2.me/theorems/f5048262-2477-49c7-9c7f-41d056a4e504
-- title:
--   Exact Pf: pb w
-- statement:
--   The Exact Pf construction uses the pb w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExactPf.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExactPf.lean#L22-L24

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_a0.hex_f9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExactPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd LateralTheory.CohomologicalPurity.Bd.ExactPf
variable {R : Type} [CommRing R] {A B D I : Cx R}

theorem LateralTheory.CohomologicalPurity.Bd.ExactPf.pb_w {i : A ⟶ B} {l r : B ⟶ D} (w : i ≫ l = i ≫ r) {n : ℤ} (c : Cochain D I n) :
    pb i (pb l c) = pb i (pb r c) := by sorry
