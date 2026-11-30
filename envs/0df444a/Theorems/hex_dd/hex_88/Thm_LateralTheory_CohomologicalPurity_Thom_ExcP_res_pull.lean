-- Prove2me | Theorems.hex_dd.hex_88.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_res_pull
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcP.res_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:36:41.463517+00:00
-- url     : https://prove2.me/theorems/dd88e52f-eaad-5b61-8c74-695e631d662c
-- title:
--   Exc P: res pull
-- statement:
--   The Exc P construction uses the res pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcPPf.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcPPf.lean#L49-L52

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_7b.hex_a3.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcPPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP

theorem LateralTheory.CohomologicalPurity.Thom.ExcP.res_pull (q : ℕ) {P' P : Arrow Spc} (φ : P' ⟶ P) (n i : ℤ) (c : Ht q P.right n i) :
    GlobalTheory.EtC.pull _ P'.hom (tw q i) n (GlobalTheory.EtC.pull _ φ.right _ n c) =
      GlobalTheory.EtC.pull _ φ.left _ n (GlobalTheory.EtC.pull _ P.hom (tw q i) n c) := by sorry
