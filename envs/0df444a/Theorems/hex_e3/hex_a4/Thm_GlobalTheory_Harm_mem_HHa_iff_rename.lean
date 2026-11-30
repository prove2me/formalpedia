-- Prove2me | Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Harm_mem_HHa_iff_rename
-- name    : GlobalTheory.Harm.mem_HHa_iff_rename
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:56:34.218395+00:00
-- url     : https://prove2.me/theorems/e3a44e36-5891-4490-bcf5-17904bce285b
-- title:
--   Harm: mem HHa iff rename
-- statement:
--   The Harm construction uses the mem HHa iff rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaLetterEquivConjugate.lean#L106-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaLetterEquivConjugate.lean#L106-L190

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

theorem GlobalTheory.Harm.mem_HHa_iff_rename [CharZero K] (a : ι → ℕ → ℕ)
    (P : MvPolynomial (Formalism.L2.Pj.Letter ι dim n) K) :
    P ∈ Formalism.L2.Pj.HHa dim n K σ Ψ a ↔ IsHarmonic (rename (typeLetterEquiv hσ hΨ hp hq n) P) ∧
      (∀ t r, IsWeightedHomogeneous (rowInd t r) (rename (typeLetterEquiv hσ hΨ hp hq n) P)
        (Sum.elim (fun i : Fin p => a t.1 i) (fun j : Fin q => a (σ t.1) j) r)) ∧
      ∀ t r r', RowLT r r' → ∀ s : ℤ, rowAdd t r r' (s : K)
        (rename (typeLetterEquiv hσ hΨ hp hq n) P) = rename (typeLetterEquiv hσ hΨ hp hq n) P := by sorry
