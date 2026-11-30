-- Prove2me | Theorems.hex_f3.hex_40.Thm_LateralTheory_CohomologicalPurity_Thom_tn_pull_cpow
-- name    : LateralTheory.CohomologicalPurity.Thom.tn_pull_cpow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:37:26.566372+00:00
-- url     : https://prove2.me/theorems/f3408f1e-55cb-594f-9bc5-dacb3ab484eb
-- title:
--   Thom: tn pull cpow
-- statement:
--   The Thom construction uses the tn pull cpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauNatPf.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauNatPf.lean#L16-L20

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_b9.hex_9b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauNatPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom

theorem LateralTheory.CohomologicalPurity.Thom.tn_pull_cpow (h : DivisorNaturality) (q : ℕ) [NeZero q] {E E' : Spc} (f : E ⟶ E') (hI : Inv q E')
    (x : Ht q E' 2 1) (k : ℕ) : pull _ f _ _ (cpow q x k) = cpow q (pull _ f _ _ x) k := by sorry
