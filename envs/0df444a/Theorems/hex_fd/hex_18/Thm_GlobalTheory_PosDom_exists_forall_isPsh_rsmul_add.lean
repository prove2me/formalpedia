-- Prove2me | Theorems.hex_fd.hex_18.Thm_GlobalTheory_PosDom_exists_forall_isPsh_rsmul_add
-- name    : GlobalTheory.PosDom.exists_forall_isPsh_rsmul_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:51:50.584592+00:00
-- url     : https://prove2.me/theorems/fd187c65-b8e7-5038-99ec-ebf8a2f1ca02
-- title:
--   Pos Dom: exists forall is Psh rsmul add
-- statement:
--   The Pos Dom construction uses the exists forall is Psh rsmul add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialsBoundedByPositive.lean#L29-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialsBoundedByPositive.lean#L29-L55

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

theorem GlobalTheory.PosDom.exists_forall_isPsh_rsmul_add [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (P L : LocPot X)
    (hP : IsPotential A P) (hpos : IsPosPot A P) (hL : IsPotential A L) :
    ∃ K₀ : ℝ, ∀ K, K₀ ≤ K → IsPsh A (P.rsmul K + L) := by sorry
