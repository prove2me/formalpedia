-- Prove2me | Theorems.hex_f3.hex_96.Thm_LateralTheory_EtaleTrace_LRingPf_cupL_apply
-- name    : LateralTheory.EtaleTrace.LRingPf.cupL_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:27:05.622348+00:00
-- url     : https://prove2.me/theorems/f396bb1d-36c9-55c5-9ffa-c20231315121
-- title:
--   LRing Pf: cup L apply
-- statement:
--   The LRing Pf construction uses the cup L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L123-L125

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
variable (l : ℕ) [Fact l.Prime]
variable (E : Spc) {n m r : ℤ} (h : n + m = r)

theorem LateralTheory.EtaleTrace.LRingPf.cupL_apply (hB : A11) (x : Hl l E n 0) (y : Hl l E m 0) (j : ℕ) :
    (cupL l E h hB x y).1 j = Ht.cast h (add_zero 0) (cup (l ^ j) (show Ht (l ^ j) E n 0 from x.1 j)
      (show Ht (l ^ j) E m 0 from y.1 j)) := by sorry
