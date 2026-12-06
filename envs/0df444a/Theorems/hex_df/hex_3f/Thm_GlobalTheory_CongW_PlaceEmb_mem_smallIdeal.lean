-- Prove2me | Theorems.hex_df.hex_3f.Thm_GlobalTheory_CongW_PlaceEmb_mem_smallIdeal
-- name    : GlobalTheory.CongW.PlaceEmb.mem_smallIdeal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:02:58.277113+00:00
-- url     : https://prove2.me/theorems/df3fbd63-33cf-5bcf-a99d-7f7e92cc54b7
-- title:
--   Place Emb: mem small Ideal
-- statement:
--   The Place Emb construction uses the mem small Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormLeOneOfIsIntegralInt.lean#L40-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormLeOneOfIsIntegralInt.lean#L40-L40

import Mathlib
import Definitions.hex_1d.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongWtLvLac
import Definitions.hex_a6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeOneOfIsIntegralInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CongW GlobalTheory.CongW.PlaceEmb
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.CongW.PlaceEmb.mem_smallIdeal (σ : K →+* PadicAlgCl p) (y : 𝓞 K) : y ∈ smallIdeal σ ↔ ‖σ (y : K)‖ < 1 := by sorry
