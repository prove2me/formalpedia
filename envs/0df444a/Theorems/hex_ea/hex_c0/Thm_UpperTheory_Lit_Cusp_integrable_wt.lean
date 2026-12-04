-- Prove2me | Theorems.hex_ea.hex_c0.Thm_UpperTheory_Lit_Cusp_integrable_wt
-- name    : UpperTheory.Lit.Cusp.integrable_wt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:28:08.917469+00:00
-- url     : https://prove2.me/theorems/eac04237-514a-5b45-9972-09a204ddc1fb
-- title:
--   Cusp: integrable wt
-- statement:
--   The Cusp construction uses the integrable wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/Weight.lean#L60-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/Weight.lean#L60-L143

import Mathlib
import Definitions.hex_0f.hex_e8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_DecaysZero
import Definitions.hex_c5.hex_f5.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IsCompactBall
import Definitions.hex_09.hex_7e.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FrobeniusBoundOfMulNearOne
import Definitions.hex_ac.hex_e7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_Weight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd UpperTheory.Lit.Cusp
open GlobalTheory.Dec (IsHaarSub IsIsoC NW IsSqIntIrr)
open scoped Topology InnerProductSpace

theorem UpperTheory.Lit.Cusp.integrable_wt :
    ∀ (n : ℕ) (ε : Fin n → Bool) (S : Subgroup (UJ ε)) (ν : Measure (UJ ε)), IsHaarSub (S : Set (UJ ε)) ν →
      Integrable (fun g : UJ ε => (wt g)⁻¹) ν := by sorry
