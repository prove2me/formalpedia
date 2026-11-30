-- Prove2me | Theorems.hex_f5.hex_f7.Thm_GlobalTheory_Harm_rename_rowShift
-- name    : GlobalTheory.Harm.rename_rowShift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:57:09.7405+00:00
-- url     : https://prove2.me/theorems/f5f71374-d06f-542d-ae11-3bc56a972862
-- title:
--   Harm: rename row Shift
-- statement:
--   The Harm construction uses the rename row Shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaLetterEquivConjugate.lean#L68-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaLetterEquivConjugate.lean#L68-L88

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

theorem GlobalTheory.Harm.rename_rowShift {τ : ι} {i i' : Fin (dim τ)} {t : {τ // Ψ τ}} {r r' : Fin p ⊕ Fin q}
    (h : halfRowEquiv hσ hΨ hp hq ⟨τ, i⟩ = (t, r')) (h' : halfRowEquiv hσ hΨ hp hq ⟨τ, i'⟩ = (t, r))
    (s : K) (P : MvPolynomial (Formalism.L2.Pj.Letter ι dim n) K) :
    rename (typeLetterEquiv hσ hΨ hp hq n) (Formalism.L2.Pj.rowShift dim n K τ i i' s P) =
      rowAdd t r r' s (rename (typeLetterEquiv hσ hΨ hp hq n) P) := by sorry
