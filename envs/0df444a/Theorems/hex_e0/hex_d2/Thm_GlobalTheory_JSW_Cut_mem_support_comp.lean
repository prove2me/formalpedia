-- Prove2me | Theorems.hex_e0.hex_d2.Thm_GlobalTheory_JSW_Cut_mem_support_comp
-- name    : GlobalTheory.JSW.Cut.mem_support_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:07.046503+00:00
-- url     : https://prove2.me/theorems/e0d2416d-c660-5d6a-870d-5968aacb449c
-- title:
--   Cut: mem support comp
-- statement:
--   The Cut construction uses the mem support comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportComp.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportComp.lean#L59-L65

import Mathlib
import Definitions.hex_49.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqOnMirabolicFin
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology GlobalTheory.SmGL GlobalTheory.Whittaker
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.Cut
open GlobalTheory.JSW.KirFin
variable {G : Type} [Monoid G]

theorem GlobalTheory.JSW.Cut.mem_support_comp {T T' : G →₀ ℂ} {k : G} (hk : k ∈ (comp T T').support) :
    ∃ a ∈ T.support, ∃ b ∈ T'.support, k = a * b := by sorry
