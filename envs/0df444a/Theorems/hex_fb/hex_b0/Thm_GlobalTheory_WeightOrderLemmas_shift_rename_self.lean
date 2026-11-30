-- Prove2me | Theorems.hex_fb.hex_b0.Thm_GlobalTheory_WeightOrderLemmas_shift_rename_self
-- name    : GlobalTheory.WeightOrderLemmas.shift_rename_self
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:22:25.437306+00:00
-- url     : https://prove2.me/theorems/fbb0d911-0d58-55a7-b85e-7a2ea6ff6fb9
-- title:
--   Weight Order Lemmas: shift rename self
-- statement:
--   The Weight Order Lemmas construction uses the shift rename self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1440-L1449
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1440-L1449

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
open Formalism.GradedWeylDivisibility GlobalTheory.FrameRead
variable {Ix : Type} [Fintype Ix] [DecidableEq Ix] {p q n : ℕ} (h : p + q ≤ n) {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.shift_rename_self {m : ℕ} {ρ : Fin m → Row Ix p q} (hρ : Function.Injective ρ) (e : Fin n → Fin n)
    (i i' : Fin m) (c : K) (H : MvPolynomial (Fin n × Fin m) K) :
    shift (ρ i) (ρ i') c (rename (fun v => ((ρ v.2, e v.1) : Lt Ix p q n)) H) =
      rename (fun v => ((ρ v.2, e v.1) : Lt Ix p q n)) (colAdd K i' i c H) := by sorry
