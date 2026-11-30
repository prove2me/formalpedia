-- Prove2me | Theorems.hex_fa.hex_5f.Thm_GlobalTheory_GamMul_UnitCell_setOf_eq_mul
-- name    : GlobalTheory.GamMul.UnitCell.setOf_eq_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:41:49.619476+00:00
-- url     : https://prove2.me/theorems/fa5f23d4-d77f-50f9-a12e-3c6d0bb6dd54
-- title:
--   Unit Cell: set Of eq mul
-- statement:
--   The Unit Cell construction uses the set Of eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralVanishesIwahori.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralVanishesIwahori.lean#L15-L19

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_b0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasCompactSupportDescend
import Definitions.hex_7b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantIntegralUnipotentCompactStatement
import Definitions.hex_99.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmallOpenCompactNormalStatement
import Definitions.hex_a0.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantIntegralVanishesIwahori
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
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.UnitCell
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}

theorem GlobalTheory.GamMul.UnitCell.setOf_eq_mul (N K : Subgroup (GL (Fin m) k)) :
    {g : GL (Fin m) k | ∃ u ∈ N, ∃ c ∈ K, g = u * c} = (N : Set (GL (Fin m) k)) * (K : Set (GL (Fin m) k)) := by sorry
