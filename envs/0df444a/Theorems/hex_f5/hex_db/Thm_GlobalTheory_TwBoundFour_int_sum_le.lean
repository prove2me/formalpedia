-- Prove2me | Theorems.hex_f5.hex_db.Thm_GlobalTheory_TwBoundFour_int_sum_le
-- name    : GlobalTheory.TwBoundFour.int_sum_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:00:06.574473+00:00
-- url     : https://prove2.me/theorems/f5db5979-ad16-5a42-9f23-5fc5ffb0e9ca
-- title:
--   Tw Bound Four: int sum le
-- statement:
--   The Tw Bound Four construction uses the int sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TsumLeOfLatticeCoordsQuadraticDecay.lean#L39-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TsumLeOfLatticeCoordsQuadraticDecay.lean#L39-L57

import Definitions.hex_c8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerAlong
import Definitions.hex_b4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TsumLeOfLatticeCoordsQuadraticDecay
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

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

theorem GlobalTheory.TwBoundFour.int_sum_le (N : ℕ) (hN : 0 < N) :
    ∑' c : ℤ, wt N c ≤ ENNReal.ofReal (5 * (N:ℝ)^2) := by sorry
