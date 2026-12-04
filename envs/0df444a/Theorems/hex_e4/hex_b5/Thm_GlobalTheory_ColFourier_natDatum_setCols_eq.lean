-- Prove2me | Theorems.hex_e4.hex_b5.Thm_GlobalTheory_ColFourier_natDatum_setCols_eq
-- name    : GlobalTheory.ColFourier.natDatum_setCols_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:00:19.781077+00:00
-- url     : https://prove2.me/theorems/e4b57b07-652e-5711-a29d-8dff3bcf3927
-- title:
--   Col Fourier: nat Datum set Cols eq
-- statement:
--   The Col Fourier construction uses the nat Datum set Cols eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PartialColumnFourierEqFiniteFourierSumDepth.lean#L20-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PartialColumnFourierEqFiniteFourierSumDepth.lean#L20-L41

import Mathlib
import Definitions.hex_8e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingPiCurry
import Definitions.hex_93.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialColumnFourierEqFiniteFourierSumDepth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.ColFourier
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.ColFourier
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A C : Type} [Fintype A] [DecidableEq C]

theorem GlobalTheory.ColFourier.natDatum_setCols_eq {ϖ : kˣ} {n : ℕ} {Φ : Matrix A C k → ℂ} (hΦ : IsNatDatum ϖ n Φ) (P : Finset C)
    (Y : Matrix A C k) {U V : Matrix A P k} (h : ∀ i j, U i j - V i j ∈ cball (ϖ ^ n)) :
    Φ (setCols P Y U) = Φ (setCols P Y V) := by sorry
