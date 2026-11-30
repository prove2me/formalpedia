-- Prove2me | Theorems.hex_e8.hex_c1.Thm_GlobalTheory_Harm_symO_le_iff
-- name    : GlobalTheory.Harm.symO_le_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:45:13.878455+00:00
-- url     : https://prove2.me/theorems/e8c1cad7-d6e5-5de4-b22f-2f8b13a9e10c
-- title:
--   Harm: sym O le iff
-- statement:
--   The Harm construction uses the sym O le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PushLettersIntCastOfIsHomogeneous.lean#L156-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PushLettersIntCastOfIsHomogeneous.lean#L156-L162

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix NumberField
open ReciprocityTheory.ChartRestriction.G.FD (cc herm)
open GlobalTheory GlobalTheory.Harm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {K : Type*} [Field K]
  {T : Type*} {p q n : ℕ}
variable (τ : T → E →+* K) {c : T → Fin p → ℕ} {c' : T → Fin q → ℕ}
  {Λ Λ' : Submodule (𝓞 E) (Fin n → E)} {P : Poly K T p q (Fin n)}

theorem GlobalTheory.Harm.symO_le_iff {A : Subalgebra (𝓞 K) (Poly K T p q (Fin n))} :
    symO p q τ Λ ≤ A ↔ (∀ t a, ∀ v ∈ Λ, (xForm t a fun k => τ t (v k)) ∈ A) ∧
      ∀ t b, ∀ v ∈ Λ, (yForm t b fun k => τ t (cc (v k))) ∈ A := by sorry
