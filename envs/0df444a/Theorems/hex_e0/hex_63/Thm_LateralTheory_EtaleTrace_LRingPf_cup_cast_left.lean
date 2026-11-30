-- Prove2me | Theorems.hex_e0.hex_63.Thm_LateralTheory_EtaleTrace_LRingPf_cup_cast_left
-- name    : LateralTheory.EtaleTrace.LRingPf.cup_cast_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:27:04.085239+00:00
-- url     : https://prove2.me/theorems/e06341cc-20c2-515f-aa0a-0627ac1b338d
-- title:
--   LRing Pf: cup cast left
-- statement:
--   The LRing Pf construction uses the cup cast left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L36-L38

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
variable {q : ℕ} {E : Spc}

theorem LateralTheory.EtaleTrace.LRingPf.cup_cast_left {n m i j n' i' : ℤ} (h1 : n = n') (h2 : i = i') (a : Ht q E n i) (b : Ht q E m j) :
    cup q (Ht.cast h1 h2 a) b = Ht.cast (by rw [h1]) (by rw [h2]) (cup q a b) := by sorry
