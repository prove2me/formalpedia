-- Prove2me | Theorems.hex_f7.hex_05.Thm_GlobalTheory_Published_nefNumerics_of_product_of_riemannRoch
-- name    : GlobalTheory.Published.nefNumerics_of_product_of_riemannRoch
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:42:37.287098+00:00
-- url     : https://prove2.me/theorems/f705e028-f262-5bbf-b8dc-dd8f6af153ba
-- title:
--   Published: nef Numerics of product of riemann Roch
-- statement:
--   The Published construction uses the nef Numerics of product of riemann Roch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefNumericsOfRiemannRoch.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefNumericsOfRiemannRoch.lean#L8-L10

import Mathlib
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_21.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefNumericsOfRiemannRoch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.nefNumerics_of_product_of_riemannRoch
    (h₁ : NefProductNonneg) (h₂ : NefRiemannRoch) : NefNumerics := by sorry
