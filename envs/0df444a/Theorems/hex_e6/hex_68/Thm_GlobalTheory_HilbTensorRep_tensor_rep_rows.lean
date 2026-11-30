-- Prove2me | Theorems.hex_e6.hex_68.Thm_GlobalTheory_HilbTensorRep_tensor_rep_rows
-- name    : GlobalTheory.HilbTensorRep.tensor_rep_rows
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:00:43.272347+00:00
-- url     : https://prove2.me/theorems/e668fa25-cd28-5e11-9ac0-a2423ba8c82a
-- title:
--   Hilb Tensor Rep: tensor rep rows
-- statement:
--   The Hilb Tensor Rep construction uses the tensor rep rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CommutantScalar.lean#L336-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CommutantScalar.lean#L336-L358

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_46.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommutantScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.HilbTensorRep

theorem GlobalTheory.HilbTensorRep.tensor_rep_rows : ∀ B : RowsAut, (∀ v, IsURepOn (UJset (B.I.ε v)) (B.σ v) ∧ IsIrredOn (UJset (B.I.ε v)) (B.σ v)) → B.σs 1 = 1 ∧ (∀ g h, B.σs (g * h) = B.σs g * B.σs h) ∧ (∀ g u, ‖B.σs g u‖ = ‖u‖) ∧ (∀ u, Continuous fun g => B.σs g u) ∧ ∀ S : Submodule ℂ B.Hs, IsClosed (S : Set B.Hs) → (∀ g, ∀ u ∈ S, B.σs g u ∈ S) → S = ⊥ ∨ S = ⊤ := by sorry
