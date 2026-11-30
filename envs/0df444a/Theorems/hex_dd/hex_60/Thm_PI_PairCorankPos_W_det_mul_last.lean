-- Prove2me | Theorems.hex_dd.hex_60.Thm_PI_PairCorankPos_W_det_mul_last
-- name    : PI.PairCorankPos.W.det_mul_last
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:18:26.950574+00:00
-- url     : https://prove2.me/theorems/dd60e64c-044b-5421-8cd5-903db0a192ef
-- title:
--   W: det mul last
-- statement:
--   The W construction uses the det mul last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PairCorankPositivity/EqZeroOfMulVec.lean#L38-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PairCorankPositivity/EqZeroOfMulVec.lean#L38-L51

import Mathlib
import Definitions.hex_b6.hex_c6.Def_Formalism_PeriodIntegrals_PairCorankPos
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.PairCorankPos PI.PairCorankPos.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem PI.PairCorankPos.W.det_mul_last {r : ℕ} (A : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (v : Fin (r + 1) → E) (c : E)
    (h : ∀ i, (A *ᵥ v) i = if i = Fin.last r then c else 0) :
    A.det * v (Fin.last r) = (A.submatrix Fin.castSucc Fin.castSucc).det * c := by sorry
