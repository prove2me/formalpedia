-- Prove2me | Theorems.hex_f1.hex_7e.Thm_P2M_GlobalTheory_T_exists_letter_bijection__b6c8e6458e4a
-- name    : P2M_GlobalTheory_T_exists_letter_bijection__b6c8e6458e4a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:14:14.188308+00:00
-- url     : https://prove2.me/theorems/f17e3e0a-86bb-5426-8564-72de9e4704bb
-- title:
--   P2 M Global Theory T exists letter bijection  b6c8e6458e4a: P2 M Global Theory T exists letter bijection  b6c8e6458e4a
-- statement:
--   The P2 M Global Theory T exists letter bijection  b6c8e6458e4a construction uses the P2 M Global Theory T exists letter bijection  b6c8e6458e4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLetterBijectionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLetterBijectionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLetterBijection
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
import Definitions.hex_87.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLetterBijectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present GlobalTheory.RedFun Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_letter_bijection__b6c8e6458e4a : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (H : LocHW l P) (S : TopSit P), ∃ τ : ZMod S.n → ZMod (Module.finrank ℚ_[l] ↥(K0 S.K)), Function.Bijective τ ∧ (∀ i, (S.W H).emb (τ i) = S.emb i) ∧ ∀ i, τ (i - 1) = τ i - 1 := by sorry

alias «GlobalTheory».«T».«exists_letter_bijection'» := P2M_GlobalTheory_T_exists_letter_bijection__b6c8e6458e4a
