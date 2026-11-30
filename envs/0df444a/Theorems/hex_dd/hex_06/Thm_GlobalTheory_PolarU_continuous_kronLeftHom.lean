-- Prove2me | Theorems.hex_dd.hex_06.Thm_GlobalTheory_PolarU_continuous_kronLeftHom
-- name    : GlobalTheory.PolarU.continuous_kronLeftHom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:17:02.199084+00:00
-- url     : https://prove2.me/theorems/dd0612fd-a697-56d6-b56a-4e35a6fd643f
-- title:
--   Polar U: continuous kron Left Hom
-- statement:
--   The Polar U construction uses the continuous kron Left Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/KroneckerTransposeMulVecVecM.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/KroneckerTransposeMulVecVecM.lean#L29-L32

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_51.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KroneckerTransposeMulVecVecM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolarU
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
open scoped Kronecker
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem GlobalTheory.PolarU.continuous_kronLeftHom : Continuous (kronLeftHom m n) := by sorry
