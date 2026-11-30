-- Prove2me | Theorems.hex_ff.hex_ac.Thm_GlobalTheory_quot_pow_maximal_charP_local_card
-- name    : GlobalTheory.quot_pow_maximal_charP_local_card
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:34:41.266792+00:00
-- url     : https://prove2.me/theorems/ffacf358-65fe-4d66-b54d-2570b67e74bf
-- title:
--   Global Theory: quot pow maximal char P local card
-- statement:
--   The Global Theory construction uses the quot pow maximal char P local card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/QuotPowMaximalCharPLocalCard.lean#L6-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/QuotPowMaximalCharPLocalCard.lean#L6-L108

import Mathlib
import Definitions.hex_48.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotPowMaximalCharPLocalCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.quot_pow_maximal_charP_local_card : ∀ (L : Type) [Field L] [NumberField L] (la J : Ideal (𝓞 L)) [la.IsMaximal] (l e b : ℕ), l.Prime → 0 < e → 0 < b → la ⊔ J = ⊤ → Ideal.span {((l : ℕ) : 𝓞 L)} = la ^ e * J → CharP (𝓞 L ⧸ la ^ (e * b)) (l ^ b) ∧ Finite (𝓞 L ⧸ la ^ (e * b)) ∧ ∃ π : 𝓞 L ⧸ la ^ (e * b), (∀ x : 𝓞 L ⧸ la ^ (e * b), ¬ IsUnit x ↔ π ∣ x) ∧ Ideal.span {((l : ℕ) : 𝓞 L ⧸ la ^ (e * b))} = Ideal.span {π ^ e} ∧ Nat.card (𝓞 L ⧸ la ^ (e * b)) = Nat.card ((𝓞 L ⧸ la ^ (e * b)) ⧸ Ideal.span {π}) ^ (b * e) := by sorry
