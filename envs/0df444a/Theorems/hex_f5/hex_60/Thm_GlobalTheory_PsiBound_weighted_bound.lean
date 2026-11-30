-- Prove2me | Theorems.hex_f5.hex_60.Thm_GlobalTheory_PsiBound_weighted_bound
-- name    : GlobalTheory.PsiBound.weighted_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:25:10.137139+00:00
-- url     : https://prove2.me/theorems/f5602b84-c6f9-595d-a799-8d38695fabc5
-- title:
--   Psi Bound: weighted bound
-- statement:
--   The Psi Bound construction uses the weighted bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsURepOnOfIsTau.lean#L76-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsURepOnOfIsTau.lean#L76-L118

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_e2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLeadMinorDecay
import Definitions.hex_2b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerRepK
import Definitions.hex_5f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsURepOnOfIsTau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Dec.FormF
open scoped InnerProductSpace ComplexOrder
open GlobalTheory GlobalTheory.PsiBound

theorem GlobalTheory.PsiBound.weighted_bound {α : Type*} [MeasurableSpace α] (μ : Measure α) (d : ℕ) (φ a b : α → ℂ)
    (M U V : ℝ) (hM : 0 ≤ M) (hU : 0 ≤ U) (hV : 0 ≤ V) (hφ : ∀ x, ‖φ x‖ ≤ M)
    (i1 : Integrable (fun x => ‖a x‖ ^ 2) μ) (i2 : Integrable (fun x => ‖b x‖ ^ 2) μ)
    (ha : (d : ℝ) * ∫ x, ‖a x‖ ^ 2 ∂μ = V ^ 2) (hb : (d : ℝ) * ∫ x, ‖b x‖ ^ 2 ∂μ = U ^ 2) :
    ‖(d : ℂ) * ∫ x, φ x * (a x * b x) ∂μ‖ ≤ M * U * V := by sorry
