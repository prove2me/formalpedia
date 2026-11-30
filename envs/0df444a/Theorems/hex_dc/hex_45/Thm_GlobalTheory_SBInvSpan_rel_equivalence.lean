-- Prove2me | Theorems.hex_dc.hex_45.Thm_GlobalTheory_SBInvSpan_rel_equivalence
-- name    : GlobalTheory.SBInvSpan.rel_equivalence
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:21.705114+00:00
-- url     : https://prove2.me/theorems/dc45ef29-7b1c-4137-9a26-75a8a8dbc7ec
-- title:
--   SBInv Span: rel equivalence
-- statement:
--   The SBInv Span construction uses the rel equivalence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean#L191-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean#L191-L192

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

theorem GlobalTheory.SBInvSpan.rel_equivalence {t c : k} (hv : valuation k t < 1) : Equivalence (Rel (m := m) (p := p) t c) := by sorry
