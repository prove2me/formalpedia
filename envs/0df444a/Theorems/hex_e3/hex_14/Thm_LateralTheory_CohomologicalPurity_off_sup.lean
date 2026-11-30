-- Prove2me | Theorems.hex_e3.hex_14.Thm_LateralTheory_CohomologicalPurity_off_sup
-- name    : LateralTheory.CohomologicalPurity.off_sup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:43:56.246183+00:00
-- url     : https://prove2.me/theorems/e3147a06-b8f5-566c-85f1-4522e52aac65
-- title:
--   Cohomological Purity: off sup
-- statement:
--   The Cohomological Purity construction uses the off sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContStepPf.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContStepPf.lean#L23-L27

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

theorem LateralTheory.CohomologicalPurity.off_sup (A : Type) [CommRing A] (I1 I2 : Ideal A) : off A (I1 ⊔ I2) = off A I1 ⊔ off A I2 := by sorry
