-- Prove2me | Theorems.hex_ef.hex_37.Thm_GlobalTheory_Diag_PG_Inhab_exists_hc
-- name    : GlobalTheory.Diag.PG.Inhab.exists_hc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:17:20.073592+00:00
-- url     : https://prove2.me/theorems/ef376da8-10ea-5070-b146-0d29975c2d82
-- title:
--   Inhab: exists hc
-- statement:
--   The Inhab construction uses the exists hc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InhabitedAtLargeScale.lean#L19-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InhabitedAtLargeScale.lean#L19-L75

import Mathlib
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGapNonemptyAndRecordNonempty
import Definitions.hex_5a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOnePrimeElements
import Definitions.hex_dc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRanksRankValFrame
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_de.hex_54.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHostWithPrimesCyclicTwoPower
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_c6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InhabitedAtLargeScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField

theorem GlobalTheory.Diag.PG.Inhab.exists_hc (R : Ranks) (Del h : ℕ) (U W B : ℤ) (hD : 1 ≤ Del) (hh : R.t + 3 ≤ 2 * h)
    (hU : ((R.k - 2 : ℕ) : ℤ) * (4 * Del) ≤ U) (hW : W ≤ 0) (hB : 1 ≤ B + W) :
    ∃ P : HCParam R, (∀ i, P.v i = ((R.k - 2 - i.1 : ℕ) : ℚ) * (4 * Del)) ∧
      (∀ hk, P.u ⟨0, hk⟩ = U + 1 / 2) ∧ (∀ hk, P.u ⟨R.k - 1, hk⟩ = W - 1 / 2) ∧
      (∀ (l : ℕ) (hl : l < R.k - 2), P.u ⟨l + 1, by omega⟩ = P.v ⟨l, by omega⟩ - 1 / 2) ∧
      (∀ j, P.b j = B + 2 * h * j.1) ∧ ∀ j, P.e j = B + 2 * h * j.1 + h := by sorry
