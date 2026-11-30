-- Prove2me | Theorems.hex_f2.hex_b7.Thm_Formalism_MainNotions_LeviCoordinates_cnd_cov_of_proved
-- name    : Formalism.MainNotions.LeviCoordinates.cnd_cov_of_proved
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:21:14.360065+00:00
-- url     : https://prove2.me/theorems/f2b7279f-d6c6-55ff-85b8-3999f2ee2f81
-- title:
--   Levi Coordinates: cnd cov of proved
-- statement:
--   The Levi Coordinates construction uses the cnd cov of proved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CndDiamOfProved.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CndDiamOfProved.lean#L12-L21

import Definitions.hex_f3.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndDiamOfKnown
import Definitions.hex_38.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndDiamOfProved
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
open Formalism.HermitianLatticeCounting.S7 (P0 b1 Ydat)

theorem Formalism.MainNotions.LeviCoordinates.cnd_cov_of_proved (n f : ℕ) (hf : 1 ≤ f) (rd ρ₀ : ℝ) (hrd : 0 < rd) (hρ₀ : 0 < ρ₀)
    (P : ℝ → Prop) (hP : ∀ R R', R ≤ R' → P R → P R')
    (h : cnd_CovLe (2 * n ^ 2 * f) (Real.sqrt (f : ℝ) / (2 * rd * ρ₀)) P) :
    P (8 * (n : ℝ) ^ 6 * (f : ℝ) ^ ((5 : ℝ) / 2) * rd * ρ₀) := by sorry
