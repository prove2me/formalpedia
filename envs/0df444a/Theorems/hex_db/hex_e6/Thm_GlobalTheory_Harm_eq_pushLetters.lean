-- Prove2me | Theorems.hex_db.hex_e6.Thm_GlobalTheory_Harm_eq_pushLetters
-- name    : GlobalTheory.Harm.eq_pushLetters
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:46:51.194854+00:00
-- url     : https://prove2.me/theorems/dbe64caf-e713-49f6-a252-f06958bd6943
-- title:
--   Harm: eq push Letters
-- statement:
--   The Harm construction uses the eq push Letters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PushLettersIntCastOfIsHomogeneous.lean#L229-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PushLettersIntCastOfIsHomogeneous.lean#L229-L242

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

theorem GlobalTheory.Harm.eq_pushLetters (A : Matrix (Fin n) (Fin n) E)
    (F : Poly K T p q (Fin n) →ₐ[K] Poly K T p q (Fin n))
    (hx : ∀ t a (v : Fin n → E), F (xForm t a fun k => τ t (v k)) =
      xForm t a fun k => τ t ((A *ᵥ v) k))
    (hy : ∀ t b (v : Fin n → E), F (yForm t b fun k => τ t (cc (v k))) =
      yForm t b fun k => τ t (cc ((A *ᵥ v) k))) : F = pushLetters p q τ A := by sorry
