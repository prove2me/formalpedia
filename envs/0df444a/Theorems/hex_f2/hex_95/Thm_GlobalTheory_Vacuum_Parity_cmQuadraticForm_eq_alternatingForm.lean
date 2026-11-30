-- Prove2me | Theorems.hex_f2.hex_95.Thm_GlobalTheory_Vacuum_Parity_cmQuadraticForm_eq_alternatingForm
-- name    : GlobalTheory.Vacuum.Parity.cmQuadraticForm_eq_alternatingForm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:17:22.11645+00:00
-- url     : https://prove2.me/theorems/f295c077-48c1-5869-89c2-dffeae28c0ff
-- title:
--   Parity: cm Quadratic Form eq alternating Form
-- statement:
--   The Parity construction uses the cm Quadratic Form eq alternating Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmQuadraticFormEqAlternatingForm.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmQuadraticFormEqAlternatingForm.lean#L76-L79

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_9a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeCovolumePosAndSelfDual
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_78.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmQuadraticFormEqAlternatingForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.Vacuum GlobalTheory.Vacuum.Parity

theorem GlobalTheory.Vacuum.Parity.cmQuadraticForm_eq_alternatingForm (D : D7) (Λ : AddSubgroup ℂ) (x : ℂ) : q1 D Λ x = gl3FieldFirst Λ (w0 D * x) x := by sorry
