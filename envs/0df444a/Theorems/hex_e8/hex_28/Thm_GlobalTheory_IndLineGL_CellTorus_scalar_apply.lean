-- Prove2me | Theorems.hex_e8.hex_28.Thm_GlobalTheory_IndLineGL_CellTorus_scalar_apply
-- name    : GlobalTheory.IndLineGL.CellTorus.scalar_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:02:38.017309+00:00
-- url     : https://prove2.me/theorems/e828dfa2-4170-520c-a8db-15b0615c9f38
-- title:
--   Cell Torus: scalar apply
-- statement:
--   The Cell Torus construction uses the scalar apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorTorusCharacter.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorTorusCharacter.lean#L16-L18

import Mathlib
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_4a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCentralScalarDistinctGeometricLemmaCells
import Definitions.hex_57.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacter
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL GlobalTheory.IndLineGL.CellTorus
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IndLineGL.CellTorus.scalar_apply {n : Type} [Fintype n] [DecidableEq n] (t : kˣ) (p q : n) :
    ((Matrix.GeneralLinearGroup.scalar n t : GL n k) : Matrix n n k) p q = if p = q then (t : k) else 0 := by sorry
