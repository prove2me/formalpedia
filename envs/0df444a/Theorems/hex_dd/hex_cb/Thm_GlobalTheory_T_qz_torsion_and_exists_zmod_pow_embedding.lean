-- Prove2me | Theorems.hex_dd.hex_cb.Thm_GlobalTheory_T_qz_torsion_and_exists_zmod_pow_embedding
-- name    : GlobalTheory.T.qz_torsion_and_exists_zmod_pow_embedding
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:02:47.112391+00:00
-- url     : https://prove2.me/theorems/ddcb1628-79fb-441d-ab33-95abe658acab
-- title:
--   T: qz torsion and exists zmod pow embedding
-- statement:
--   The T construction uses the qz torsion and exists zmod pow embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QzTorsionZmodEmbeddingStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QzTorsionZmodEmbeddingStatement.lean#L7-L8

import Mathlib
import Definitions.hex_64.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QzTorsionZmodEmbedding
import Mathlib
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_be.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QzTorsionZmodEmbeddingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.qz_torsion_and_exists_zmod_pow_embedding : ∀ (l : ℕ) [Fact l.Prime], (∀ a : QZ l, ∃ r : ℕ, (l : ℤ_[l]) ^ r • a = 0) ∧ ∀ r : ℕ, ∃ ι : ZMod (l ^ r) →+ QZ l, Function.Injective ι ∧ (∀ a : QZ l, (l : ℤ_[l]) ^ r • a = 0 ↔ a ∈ Set.range ι) ∧ ∀ (x : ℤ_[l]) (y : ZMod (l ^ r)), ι (PadicInt.toZModPow r x * y) = x • ι y := by sorry
