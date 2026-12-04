-- Prove2me | Theorems.hex_fe.hex_dd.Thm_GlobalTheory_TwBoundFour_pi_sum_le
-- name    : GlobalTheory.TwBoundFour.pi_sum_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:00:27.318962+00:00
-- url     : https://prove2.me/theorems/feddcdf0-42e1-5948-85b8-c372829ae127
-- title:
--   Tw Bound Four: pi sum le
-- statement:
--   The Tw Bound Four construction uses the pi sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TsumLeOfLatticeCoordsQuadraticDecay.lean#L59-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TsumLeOfLatticeCoordsQuadraticDecay.lean#L59-L74

import Definitions.hex_c8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerAlong
import Definitions.hex_b4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TsumLeOfLatticeCoordsQuadraticDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.MixedTerm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped ENNReal
open GlobalTheory GlobalTheory.TwBoundFour

theorem GlobalTheory.TwBoundFour.pi_sum_le (n : ℕ) (f : ℤ → ℝ≥0∞) :
    ∑' c : Fin n → ℤ, ∏ j, f (c j) ≤ (∑' z, f z) ^ n := by sorry
