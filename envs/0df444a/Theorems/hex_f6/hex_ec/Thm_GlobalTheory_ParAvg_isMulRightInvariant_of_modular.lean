-- Prove2me | Theorems.hex_f6.hex_ec.Thm_GlobalTheory_ParAvg_isMulRightInvariant_of_modular
-- name    : GlobalTheory.ParAvg.isMulRightInvariant_of_modular
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T17:08:14.6096+00:00
-- url     : https://prove2.me/theorems/f6ecb29e-8620-5396-84ec-3c0574151dcf
-- title:
--   Par Avg: is Mul Right Invariant of modular
-- statement:
--   The Par Avg construction uses the is Mul Right Invariant of modular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMulRightInvariantOfModular.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMulRightInvariantOfModular.lean#L12-L15

import Mathlib
import Definitions.hex_82.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedStabX
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_b3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantOfModular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM GlobalTheory.KSTransfer GlobalTheory.ParAvg MeasureTheory MeasureTheory.Measure
open scoped Matrix NNReal
open GlobalTheory GlobalTheory.ParAvg

theorem GlobalTheory.ParAvg.isMulRightInvariant_of_modular {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegular]
    (h : ∀ g : G, modularCharacterFun g = 1) : μ.IsMulRightInvariant := by sorry
