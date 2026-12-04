-- Prove2me | Theorems.hex_db.hex_f8.Thm_GlobalTheory_MulVarSpan_sq_ne
-- name    : GlobalTheory.MulVarSpan.sq_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:06:51.992778+00:00
-- url     : https://prove2.me/theorems/dbf89e3f-3d9e-5dbc-8a72-3bf51c2993a5
-- title:
--   Mul Var Span: sq ne
-- statement:
--   The Mul Var Span construction uses the sq ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockVariableMultiplicationMemSpanHeisenbergOpera.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockVariableMultiplicationMemSpanHeisenbergOpera.lean#L23-L25

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_9c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVariableMultiplicationMemSpanHeisenbergOpera
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory GlobalTheory.MulVarSpan
variable {P Q R S : ℕ}

theorem GlobalTheory.MulVarSpan.sq_ne (l : Ln P Q R S) : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by sorry
