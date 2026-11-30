-- Prove2me | Theorems.hex_fe.hex_bf.Thm_GlobalTheory_PsRoot_mem_of_isAlgebraic_of_isAlgClosed
-- name    : GlobalTheory.PsRoot.mem_of_isAlgebraic_of_isAlgClosed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:02:01.977795+00:00
-- url     : https://prove2.me/theorems/febfdfc5-d053-4ffe-90d9-7e88b4daf3ce
-- title:
--   Ps Root: mem of is Algebraic of is Alg Closed
-- statement:
--   The Ps Root construction uses the mem of is Algebraic of is Alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoeffMemRangeOfIsRoot.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoeffMemRangeOfIsRoot.lean#L14-L22

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_d8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgebraicOfFiniteComplexAutomorphismOrbitStatement
import Definitions.hex_25.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffMemRangeOfIsRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
open GlobalTheory GlobalTheory.PsRoot

theorem GlobalTheory.PsRoot.mem_of_isAlgebraic_of_isAlgClosed (E : Subfield ℂ) [IsAlgClosed E] {x : ℂ}
    (hx : IsAlgebraic E x) : x ∈ E := by sorry
