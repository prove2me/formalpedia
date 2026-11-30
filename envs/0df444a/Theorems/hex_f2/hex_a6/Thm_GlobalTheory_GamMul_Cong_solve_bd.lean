-- Prove2me | Theorems.hex_f2.hex_a6.Thm_GlobalTheory_GamMul_Cong_solve_bd
-- name    : GlobalTheory.GamMul.Cong.solve_bd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:02:07.357137+00:00
-- url     : https://prove2.me/theorems/f2a64ccc-c67b-5be0-b9e5-7a12b4559423
-- title:
--   Cong: solve bd
-- statement:
--   The Cong construction uses the solve bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmallOpenCompactNormal.lean#L57-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmallOpenCompactNormal.lean#L57-L75

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_dd.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixIntegralIntegrableLinear
import Definitions.hex_62.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmallOpenCompactNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
noncomputable section
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.Cong
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.GamMul.Cong.solve_bd {a : Type} [Fintype a] [DecidableEq a] {A : Matrix a a k} (hA : ∀ i j, valuation k ((A - 1) i j) < 1)
    {x : a → k} {s : ValueGroupWithZero k} (hb : ∀ i, valuation k ((A *ᵥ x) i) ≤ s) (i : a) :
    valuation k (x i) ≤ s := by sorry
