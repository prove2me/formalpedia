-- Prove2me | Theorems.hex_f4.hex_26.Thm_GlobalTheory_ThetaFacCompl_q_span_left
-- name    : GlobalTheory.ThetaFacCompl.q_span_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:11:17.680246+00:00
-- url     : https://prove2.me/theorems/f42624b7-09ca-54a6-9810-2bd2f76b6058
-- title:
--   Theta Fac Compl: q span left
-- statement:
--   The Theta Fac Compl construction uses the q span left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOfMemSpanImage.lean#L37-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOfMemSpanImage.lean#L37-L46

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaFacCompl
open scoped ComplexConjugate
variable {M : Type*} [AddCommGroup M] [Module ℂ M] (Z : Submodule ℂ M) (q : M → M → ℂ)

theorem GlobalTheory.ThetaFacCompl.q_span_left (hadd : ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, q (a + b) c = q a c + q b c)
    (hsmul : ∀ a ∈ Z, ∀ c ∈ Z, ∀ t : ℂ, q (t • a) c = t * q a c) {S : Set M} (hS : S ⊆ Z) {r : M} (hr : r ∈ Z)
    (h : ∀ u ∈ S, q u r = 0) : ∀ n ∈ Submodule.span ℂ S, q n r = 0 := by sorry
