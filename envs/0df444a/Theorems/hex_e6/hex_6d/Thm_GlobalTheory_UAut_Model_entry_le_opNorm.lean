-- Prove2me | Theorems.hex_e6.hex_6d.Thm_GlobalTheory_UAut_Model_entry_le_opNorm
-- name    : GlobalTheory.UAut.Model.entry_le_opNorm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:18:14.883589+00:00
-- url     : https://prove2.me/theorems/e66d71ad-ff23-5fb9-9088-d6782f482bc3
-- title:
--   Model: entry le op Norm
-- statement:
--   The Model construction uses the entry le op Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsNotIsConstTerm.lean#L295-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsNotIsConstTerm.lean#L295-L303

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_8f.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotIsConstTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ContDiff
open GlobalTheory GlobalTheory.UAut GlobalTheory.UAut.Model
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem GlobalTheory.UAut.Model.entry_le_opNorm (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : ‖A i j‖₊ ≤ opNorm A := by sorry
