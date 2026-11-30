-- Prove2me | Theorems.hex_ef.hex_46.Thm_GlobalTheory_Harm_HHa_eq_zero_or_rowHighest
-- name    : GlobalTheory.Harm.HHa_eq_zero_or_rowHighest
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:42:15.3451+00:00
-- url     : https://prove2.me/theorems/ef46201c-cc54-5b99-899d-23bb850016de
-- title:
--   Harm: HHa eq zero or row Highest
-- statement:
--   The Harm construction uses the HHa eq zero or row Highest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaLetterEquivConjugate.lean#L212-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaLetterEquivConjugate.lean#L212-L309

import Mathlib
import Definitions.hex_4e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoordLetterEquivApplyConjugate
import Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open GlobalTheory GlobalTheory.Harm
variable {ι : Type} {σ : ι → ι} {Ψ : ι → Prop} {dim : ι → ℕ} {p q : ℕ}
  (hσ : Function.Involutive σ) (hΨ : ∀ τ, ¬ Ψ τ ↔ Ψ (σ τ))
  (hp : ∀ τ, Ψ τ → dim τ = p) (hq : ∀ τ, Ψ τ → dim (σ τ) = q) (n : ℕ)
variable {n}
variable {K : Type} [Field K]

theorem GlobalTheory.Harm.HHa_eq_zero_or_rowHighest [CharZero K] [Fintype ι] [Fintype {τ // Ψ τ}] (a : ι → ℕ → ℕ) :
    (∀ P : MvPolynomial (Formalism.L2.Pj.Letter ι dim n) K, P ∈ Formalism.L2.Pj.HHa dim n K σ Ψ a → P = 0) ∨
      ∃ (k : {τ // Ψ τ} → Fin p → ℕ) (k' : {τ // Ψ τ} → Fin q → ℕ),
        typeDegree k k' = ∑ τ, ∑ i : Fin (dim τ), a τ i ∧
        ∀ P : MvPolynomial (Formalism.L2.Pj.Letter ι dim n) K, P ∈ Formalism.L2.Pj.HHa dim n K σ Ψ a ↔
          rename (typeLetterEquiv hσ hΨ hp hq n) P ∈ rowHighest K k k' := by sorry
