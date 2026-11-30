-- Prove2me | Theorems.hex_e7.hex_1c.Thm_LateralTheory_KummerTheory_LHCut_lk_pull_spMap
-- name    : LateralTheory.KummerTheory.LHCut.lk_pull_spMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:26:53.767732+00:00
-- url     : https://prove2.me/theorems/e71c2108-8071-5613-ac68-7a8f696435ba
-- title:
--   LHCut: lk pull sp Map
-- statement:
--   The LHCut construction uses the lk pull sp Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LocKerPf.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LocKerPf.lean#L39-L42

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_fa.hex_cf.Def_Development_EtaleCohomology_KummerTheory_LocKerPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.LHCut

theorem LateralTheory.KummerTheory.LHCut.lk_pull_spMap {A B C : CommRingCat.{0}} (f : A ⟶ B) (g : B ⟶ C) {n i : ℤ} {q : ℕ} (x : Ht q (sp A) n i) :
    pull _ (spMap (f ≫ g).hom) _ _ x = pull _ (spMap g.hom) _ _ (pull _ (spMap f.hom) _ _ x) := by sorry
