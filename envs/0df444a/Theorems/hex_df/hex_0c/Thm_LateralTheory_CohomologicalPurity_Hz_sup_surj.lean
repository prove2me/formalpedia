-- Prove2me | Theorems.hex_df.hex_0c.Thm_LateralTheory_CohomologicalPurity_Hz_sup_surj
-- name    : LateralTheory.CohomologicalPurity.Hz.sup_surj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:44:21.275838+00:00
-- url     : https://prove2.me/theorems/df0c67bf-3c01-47f2-8fa6-2c13b36fd05b
-- title:
--   Hz: sup surj
-- statement:
--   The Hz construction uses the sup surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafSupPf.lean#L39-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafSupPf.lean#L39-L62

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_ce.hex_96.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSupPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz
variable {A S S' : Type} [CommRing A] [CommRing S] [CommRing S'] [Algebra A S] [Algebra A S'] (I : Ideal A)

theorem LateralTheory.CohomologicalPurity.Hz.sup_surj (hs : ∀ s : S, ∃ a : A, s - algebraMap A S a ∈ I.map (algebraMap A S))
    (hs' : ∀ s : S', ∃ a : A, s - algebraMap A S' a ∈ I.map (algebraMap A S')) (t : S ⊗[A] S') :
    ∃ a : A, t - algebraMap A (S ⊗[A] S') a ∈ I.map (algebraMap A (S ⊗[A] S')) := by sorry
