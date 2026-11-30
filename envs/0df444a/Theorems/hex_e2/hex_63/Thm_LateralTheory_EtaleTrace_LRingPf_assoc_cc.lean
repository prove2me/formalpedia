-- Prove2me | Theorems.hex_e2.hex_63.Thm_LateralTheory_EtaleTrace_LRingPf_assoc_cc
-- name    : LateralTheory.EtaleTrace.LRingPf.assoc_cc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:27:05.640617+00:00
-- url     : https://prove2.me/theorems/e26383b6-f742-5bb4-9d0c-249be5a5df6a
-- title:
--   LRing Pf: assoc cc
-- statement:
--   The LRing Pf construction uses the assoc cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L165-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L165-L169

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LRingPf
variable {q : ℕ} {E E' : Spc} {n m r : ℤ} (h : n + m = r)

theorem LateralTheory.EtaleTrace.LRingPf.assoc_cc (h6 : DivisorRingCompatibility) [NeZero q] {k s t w : ℤ} (h1 : n + m = s) (h2 : s + k = w) (h3 : m + k = t) (h4 : n + t = w)
    (a : Ht q E n 0) (b : Ht q E m 0) (c : Ht q E k 0) :
    Ht.cast h2 (add_zero 0) (cup q (Ht.cast h1 (add_zero 0) (cup q a b)) c) =
      Ht.cast h4 (add_zero 0) (cup q a (Ht.cast h3 (add_zero 0) (cup q b c))) := by sorry
