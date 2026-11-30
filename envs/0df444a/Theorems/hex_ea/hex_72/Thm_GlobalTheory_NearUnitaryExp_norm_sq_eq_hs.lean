-- Prove2me | Theorems.hex_ea.hex_72.Thm_GlobalTheory_NearUnitaryExp_norm_sq_eq_hs
-- name    : GlobalTheory.NearUnitaryExp.norm_sq_eq_hs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T06:59:28.701474+00:00
-- url     : https://prove2.me/theorems/ea7289ac-dfef-5515-97e1-3d7678dcc7df
-- title:
--   Near Unitary Exp: norm sq eq hs
-- statement:
--   The Near Unitary Exp construction uses the norm sq eq hs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormExpSubOneLeExpNorm.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormExpSubOneLeExpNorm.lean#L32-L33

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_8a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormExpSubOneLeExpNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory
open GlobalTheory.NearUnitaryExp
open scoped Matrix.Norms.Frobenius
variable {n : ℕ}

theorem GlobalTheory.NearUnitaryExp.norm_sq_eq_hs (A : Matrix (Fin n) (Fin n) ℂ) : ‖A‖ ^ 2 = hs A := by sorry
