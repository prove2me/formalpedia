-- Prove2me | Theorems.hex_e5.hex_e4.Thm_GlobalTheory_DefLift_rowLie_mul
-- name    : GlobalTheory.DefLift.rowLie_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:37:32.307766+00:00
-- url     : https://prove2.me/theorems/e5e4dc41-c788-545b-ac29-ae5c346aa6cb
-- title:
--   Def Lift: row Lie mul
-- statement:
--   The Def Lift construction uses the row Lie mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSumUnitarySubstitutionsEqRowLie.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSumUnitarySubstitutionsEqRowLie.lean#L37-L40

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
variable {ι : Type} {m n : ℕ}

theorem GlobalTheory.DefLift.rowLie_mul (τ : ι) (k l : Fin m) (P Q : Pol ι m n) :
    rowLie n τ k l (P * Q) = rowLie n τ k l P * Q + P * rowLie n τ k l Q := by sorry
