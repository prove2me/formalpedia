-- Prove2me | Theorems.hex_ef.hex_06.Thm_GlobalTheory_SBInvSpan_int_mul
-- name    : GlobalTheory.SBInvSpan.int_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:54:41.404869+00:00
-- url     : https://prove2.me/theorems/ef061dc1-3ce5-4f3e-82e1-d1d2b786fb39
-- title:
--   SBInv Span: int mul
-- statement:
--   The SBInv Span construction uses the int mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean#L23-L25

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix
open Filter Topology GlobalTheory.SplitWeil GlobalTheory.SplitFlip
noncomputable section
open GlobalTheory GlobalTheory.SBInvSpan
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m p q : Type}

theorem GlobalTheory.SBInvSpan.int_mul [Fintype p] {X : Matrix m p k} {Y : Matrix p q k} (hX : ∀ i j, X i j ∈ 𝒪[k])
    (hY : ∀ i j, Y i j ∈ 𝒪[k]) : ∀ i j, (X * Y) i j ∈ 𝒪[k] := by sorry
