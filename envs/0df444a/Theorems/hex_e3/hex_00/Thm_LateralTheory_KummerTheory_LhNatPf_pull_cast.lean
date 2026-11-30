-- Prove2me | Theorems.hex_e3.hex_00.Thm_LateralTheory_KummerTheory_LhNatPf_pull_cast
-- name    : LateralTheory.KummerTheory.LhNatPf.pull_cast
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:26:29.59714+00:00
-- url     : https://prove2.me/theorems/e300f25e-8e56-5c20-9089-18e9e65a93f0
-- title:
--   Lh Nat Pf: pull cast
-- statement:
--   The Lh Nat Pf construction uses the pull cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LhNatPf.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LhNatPf.lean#L8-L10

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_f1.hex_6b.Def_Development_EtaleCohomology_KummerTheory_LhNatPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.LhNatPf

theorem LateralTheory.KummerTheory.LhNatPf.pull_cast (q : ℕ) {E E' : Spc} (f : E ⟶ E') {n i n' i' : ℤ} (hn : n = n') (hi : i = i') (x : Ht q E' n i) :
    pull _ f _ _ (x.cast hn hi) = Ht.cast hn hi (pull _ f _ _ x : Ht q E n i) := by sorry
