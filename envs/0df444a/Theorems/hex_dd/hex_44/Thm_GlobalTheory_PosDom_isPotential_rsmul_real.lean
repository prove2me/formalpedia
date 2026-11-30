-- Prove2me | Theorems.hex_dd.hex_44.Thm_GlobalTheory_PosDom_isPotential_rsmul_real
-- name    : GlobalTheory.PosDom.isPotential_rsmul_real
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:22:29.982805+00:00
-- url     : https://prove2.me/theorems/dd447797-5631-42d0-8770-bc070038cad7
-- title:
--   Pos Dom: is Potential rsmul real
-- statement:
--   The Pos Dom construction uses the is Potential rsmul real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialsBoundedByPositive.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialsBoundedByPositive.lean#L20-L27

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialMinusSmallMultiplePsh
import Definitions.hex_a9.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BoundaryPolynomialFunctions
import Definitions.hex_d8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialsBoundedByPositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PosDom
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.PosDom.isPotential_rsmul_real {A : FinHolAtlas e X} {P : LocPot X} (hP : IsPotential A P) (c : ℝ) :
    IsPotential A (P.rsmul c) := by sorry
