-- Prove2me | Theorems.hex_ef.hex_29.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_glue_cocycle
-- name    : LateralTheory.CohomologicalPurity.Bd.ExactPf.glue_cocycle
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:35:29.333074+00:00
-- url     : https://prove2.me/theorems/ef296082-8c27-55a9-b2ed-75770607aecf
-- title:
--   Exact Pf: glue cocycle
-- statement:
--   The Exact Pf construction uses the glue cocycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExactPf.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExactPf.lean#L42-L48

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

theorem LateralTheory.CohomologicalPurity.Bd.ExactPf.glue_cocycle {i : A ⟶ B} {l r : B ⟶ D} (h : Good i l r I) {k : ℤ} (c c' : Cochain B I k)
    (hc : δ k (k + 1) c = 0) (hc' : δ k (k + 1) c' = 0) (he : pb i c = pb i c') :
    ∃ b : Cocycle D I k, pb l b.1 = c ∧ pb r b.1 = c' := by sorry
