-- Prove2me | Theorems.hex_f7.hex_04.Thm_P2M_GlobalTheory_CompanionTheory_UnitFL_unitFn_of_notMem__dbe80c5b8bf4
-- name    : P2M_GlobalTheory_CompanionTheory_UnitFL_unitFn_of_notMem__dbe80c5b8bf4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:13:46.872355+00:00
-- url     : https://prove2.me/theorems/f704ee2a-776e-4ca4-90aa-57117ddaa27a
-- title:
--   P2 M Global Theory Companion Theory Unit FL unit Fn of not Mem  dbe80c5b8bf4: P2 M Global Theory Companion Theory Unit FL unit Fn of not Mem  dbe80c5b8bf4
-- statement:
--   The P2 M Global Theory Companion Theory Unit FL unit Fn of not Mem  dbe80c5b8bf4 construction uses the P2 M Global Theory Companion Theory Unit FL unit Fn of not Mem  dbe80c5b8bf4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L335-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L335-L338

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section
variable {k E : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E]

theorem P2M_GlobalTheory_CompanionTheory_UnitFL_unitFn_of_notMem__dbe80c5b8bf4 {F : Type*} [Field F] [ValuativeRel F] {n : ℕ} {x : GL (Fin n) F}
    (hx : x ∉ unitGL (n := Fin n) F) : unitFn (n := Fin n) F x = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«UnitFL».«unitFn_of_notMem'» := P2M_GlobalTheory_CompanionTheory_UnitFL_unitFn_of_notMem__dbe80c5b8bf4
