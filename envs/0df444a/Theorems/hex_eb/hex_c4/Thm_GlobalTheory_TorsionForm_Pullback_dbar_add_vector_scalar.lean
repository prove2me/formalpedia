-- Prove2me | Theorems.hex_eb.hex_c4.Thm_GlobalTheory_TorsionForm_Pullback_dbar_add_vector_scalar
-- name    : GlobalTheory.TorsionForm.Pullback.dbar_add_vector_scalar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:41:32.663188+00:00
-- url     : https://prove2.me/theorems/ebc42c57-3ba4-531c-8a84-e24ccb891d43
-- title:
--   Pullback: dbar add vector scalar
-- statement:
--   The Pullback construction uses the dbar add vector scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L62-L63

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable {m : ℕ}

theorem GlobalTheory.TorsionForm.Pullback.dbar_add_vector_scalar (f : E → ℂ) (b v w : E) : d01 f b (v + w) = d01 f b v + d01 f b w := by sorry
