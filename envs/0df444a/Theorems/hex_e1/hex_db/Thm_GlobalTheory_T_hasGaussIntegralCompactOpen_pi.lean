-- Prove2me | Theorems.hex_e1.hex_db.Thm_GlobalTheory_T_hasGaussIntegralCompactOpen_pi
-- name    : GlobalTheory.T.hasGaussIntegralCompactOpen_pi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T21:33:59.43722+00:00
-- url     : https://prove2.me/theorems/e1db762f-7fa8-47d0-a87a-bbabe3df1a92
-- title:
--   T: has Gauss Integral Compact Open pi
-- statement:
--   The T construction uses the has Gauss Integral Compact Open pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasGaussIntegralCompactOpenPiStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasGaussIntegralCompactOpenPiStatement.lean#L9-L10

import Mathlib
import Definitions.hex_39.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGaussIntegralCompactOpenPi
import Definitions.hex_34.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnipVal
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_6f.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGaussIntegralCompactOpenPiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.KSp GlobalTheory.SplitUnitary
open GlobalTheory.WeilM (UG IsQuad IsHerm ResEtaPow)
open GlobalTheory.SplitWeil (SB nabs)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hasGaussIntegralCompactOpen_pi : ∀ (Y : Type) [AddCommGroup Y] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] (_ : Good Y) (μ : Measure Y) [μ.IsAddHaarMeasure] (ι : Type) [Fintype ι] (f : ι → Y → ℂ) (γ : ι → ℂ), (∀ i, HasGauss μ (f i) (γ i)) → HasGauss (Measure.pi fun _ : ι => μ) (fun x => ∏ i, f i (x i)) (∏ i, γ i) := by sorry
