-- Prove2me | Theorems.hex_dc.hex_93.Thm_GlobalTheory_FinGL_LeviWh_mem_eig
-- name    : GlobalTheory.FinGL.LeviWh.mem_eig
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:17:47.791598+00:00
-- url     : https://prove2.me/theorems/dc930356-2a86-4cba-9420-c18b08050834
-- title:
--   Levi Wh: mem eig
-- statement:
--   The Levi Wh construction uses the mem eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigCongr.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigCongr.lean#L20-L22

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_db.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.LeviWh
open Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}

theorem GlobalTheory.FinGL.LeviWh.mem_eig {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ G V) (S : Set G)
    (χ : G → ℂ) (v : V) : v ∈ eig τ S χ ↔ ∀ g ∈ S, τ g v = χ g • v := by sorry
