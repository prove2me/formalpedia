-- Prove2me | Theorems.hex_f0.hex_d7.Thm_GlobalTheory_AutGrowth_self_mem_spanK
-- name    : GlobalTheory.AutGrowth.self_mem_spanK
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T01:37:26.257844+00:00
-- url     : https://prove2.me/theorems/f0d73288-c749-513c-ac97-a3122df3e99d
-- title:
--   Aut Growth: self mem span K
-- statement:
--   The Aut Growth construction uses the self mem span K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfMemSpanK.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfMemSpanK.lean#L27-L28

import Mathlib
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrowthOfTame
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory
open GlobalTheory GlobalTheory.AutGrowth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.AutGrowth.self_mem_spanK (φ : Sm E a) : φ ∈ spanK E a φ := by sorry
