-- Prove2me | Theorems.hex_e2.hex_8f.Thm_GlobalTheory_TorsionForm_Pullback_dbar_real_smul_scalar
-- name    : GlobalTheory.TorsionForm.Pullback.dbar_real_smul_scalar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:41:38.016663+00:00
-- url     : https://prove2.me/theorems/e28f21db-52b0-5183-9cfd-e38c615f7546
-- title:
--   Pullback: dbar real smul scalar
-- statement:
--   The Pullback construction uses the dbar real smul scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L97-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L97-L99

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

theorem GlobalTheory.TorsionForm.Pullback.dbar_real_smul_scalar (f : E → ℂ) (b v : E) (r : ℝ) :
    d01 f b (r • v) = r • d01 f b v := by sorry
