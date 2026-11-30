-- Prove2me | Theorems.hex_de.hex_2d.Thm_GlobalTheory_SBInvSpan_rel_trans
-- name    : GlobalTheory.SBInvSpan.rel_trans
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:59:00.896507+00:00
-- url     : https://prove2.me/theorems/de2d86a9-7a31-4430-b19e-7125b51f1aa4
-- title:
--   SBInv Span: rel trans
-- statement:
--   The SBInv Span construction uses the rel trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean#L152-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean#L152-L159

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
variable {m p : Type} [Fintype m] [DecidableEq m]

theorem GlobalTheory.SBInvSpan.rel_trans {t c : k} (ht : t ∈ 𝒪[k]) {X Y Z : Matrix m p k} (h1 : Rel t c X Y) (h2 : Rel t c Y Z) :
    Rel t c X Z := by sorry
