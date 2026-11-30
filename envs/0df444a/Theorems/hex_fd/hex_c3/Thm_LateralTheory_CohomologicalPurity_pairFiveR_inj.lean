-- Prove2me | Theorems.hex_fd.hex_c3.Thm_LateralTheory_CohomologicalPurity_pairFiveR_inj
-- name    : LateralTheory.CohomologicalPurity.pairFiveR_inj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:44:13.349165+00:00
-- url     : https://prove2.me/theorems/fdc335f9-7b02-5ef9-a7f6-72bee940b97b
-- title:
--   Cohomological Purity: pair Five R inj
-- statement:
--   The Cohomological Purity construction uses the pair Five R inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContStepPf.lean#L184-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContStepPf.lean#L184-L212

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_9f.hex_48.Def_Development_EtaleCohomology_CohomologicalPurity_OffContStepPf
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

theorem LateralTheory.CohomologicalPurity.pairFiveR_inj (bd : LeafBd) (q : ℕ) {J : Type} [SmallCategory J] [IsFiltered J] (F : Jᵒᵖ ⥤ Arrow Spc)
    (P : Arrow Spc) (c : ∀ j, P ⟶ F.obj (op j)) (hc : ∀ j k (f : j ⟶ k), c k ≫ F.map f.op = c j)
    (hm : ∀ j, Mono (F.obj (op j)).hom) (hP : Mono P.hom) (i : ℤ) (hL : ∀ m, ContL q F P c m i)
    (hS : ∀ m, ContS q F P c m i) (m : ℤ) (j : J) (y : Ht q (F.obj (op j)).right (m + 1) i)
    (hy : pull _ (c j).right (tw q i) (m + 1) y = 0) :
    ∃ (k : J) (f : j ⟶ k), pull _ (F.map f.op).right (tw q i) (m + 1) y = 0 := by sorry
