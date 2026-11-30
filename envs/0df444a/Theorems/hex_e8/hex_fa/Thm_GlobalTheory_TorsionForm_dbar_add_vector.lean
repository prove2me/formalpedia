-- Prove2me | Theorems.hex_e8.hex_fa.Thm_GlobalTheory_TorsionForm_dbar_add_vector
-- name    : GlobalTheory.TorsionForm.dbar_add_vector
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:48:00.525371+00:00
-- url     : https://prove2.me/theorems/e8fa8aa5-16c6-4af8-a53a-6ccef38292b5
-- title:
--   Torsion Form: dbar add vector
-- statement:
--   The Torsion Form construction uses the dbar add vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicConnectionAddSection.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicConnectionAddSection.lean#L67-L72

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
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
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable {m : ℕ} {s₁ s₂ : Pt E g → Ext m} {P : Pt E g}

theorem GlobalTheory.TorsionForm.dbar_add_vector (h₁ : DifferentiableAt ℝ s₁ P) (h₂ : DifferentiableAt ℝ s₂ P) (v : Pt E g) :
    d01 (fun Q => s₁ Q + s₂ Q) P v = d01 s₁ P v + d01 s₂ P v := by sorry
