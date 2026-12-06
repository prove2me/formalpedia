-- Prove2me | Theorems.hex_fe.hex_98.Thm_GlobalTheory_IntTerm_ptEntry_row
-- name    : GlobalTheory.IntTerm.ptEntry_row
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:13:37.717196+00:00
-- url     : https://prove2.me/theorems/fe982801-a2cb-551f-9069-b79c59e29725
-- title:
--   Int Term: pt Entry row
-- statement:
--   The Int Term construction uses the pt Entry row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PtMatInjective.lean#L18-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PtMatInjective.lean#L18-L36

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_fc.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtMatInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob Formalism.MainNotions.S
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]

theorem GlobalTheory.IntTerm.ptEntry_row : ∀ (bs : List (E × ℕ)), (∀ b ∈ bs, b.1 ≠ 0 ∧ 1 ≤ b.2) →
    ∀ a < (bs.map Prod.snd).sum, ∃ c < (bs.map Prod.snd).sum,
      ptEntry bs a c ≠ 0 ∧ ∀ b, b ≠ c → ptEntry bs a b = 0
  := by sorry
