-- Prove2me | Theorems.hex_f4.hex_7e.Thm_GlobalTheory_CurvRemainder_ell_bound
-- name    : GlobalTheory.CurvRemainder.ell_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:39:19.329514+00:00
-- url     : https://prove2.me/theorems/f47e7a40-511c-4560-af0e-1dfd60795116
-- title:
--   Curv Remainder: ell bound
-- statement:
--   The Curv Remainder construction uses the ell bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedFormDichotomy.lean#L97-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedFormDichotomy.lean#L97-L119

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CurvRemainder
open ComplexConjugate
variable {n : Type} [Fintype n]

theorem GlobalTheory.CurvRemainder.ell_bound {a b σ ρ N K l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hρ : 0 ≤ ρ) (hba : ρ * b ≤ a) (h1 : |l| ≤ K * N ^ 2 * (σ + ρ * (1 - σ)))
    (h2 : |l| ≤ K * N ^ 2 * (1 - σ)) :
    |(a - b) * l| ≤ 2 * |K| * N ^ 2 * ((1 - σ) * a + σ * b) := by sorry
