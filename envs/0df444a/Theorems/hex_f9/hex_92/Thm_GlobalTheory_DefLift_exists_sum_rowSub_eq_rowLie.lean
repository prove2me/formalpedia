-- Prove2me | Theorems.hex_f9.hex_92.Thm_GlobalTheory_DefLift_exists_sum_rowSub_eq_rowLie
-- name    : GlobalTheory.DefLift.exists_sum_rowSub_eq_rowLie
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:15:15.684836+00:00
-- url     : https://prove2.me/theorems/f992fe30-45ab-5994-bc14-a19d46c35844
-- title:
--   Def Lift: exists sum row Sub eq row Lie
-- statement:
--   The Def Lift construction uses the exists sum row Sub eq row Lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSumUnitarySubstitutionsEqRowLie.lean#L120-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSumUnitarySubstitutionsEqRowLie.lean#L120-L134

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_2d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RowActCoefPolyAndUnitaryDense
import Definitions.hex_a7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSumUnitarySubstitutionsEqRowLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.DefLift
open GlobalTheory GlobalTheory.DefLift

theorem GlobalTheory.DefLift.exists_sum_rowSub_eq_rowLie (ι : Type) [Fintype ι] (m n d : ℕ) (τ : ι) (k l : Fin m) :
    ∃ (s : Finset (Matrix.unitaryGroup (Fin m) ℂ)) (c : Matrix.unitaryGroup (Fin m) ℂ → ℂ),
      ∀ P : Pol ι m n, P.totalDegree ≤ d → ∑ u ∈ s, c u • rowSub n τ u P = rowLie n τ k l P := by sorry
