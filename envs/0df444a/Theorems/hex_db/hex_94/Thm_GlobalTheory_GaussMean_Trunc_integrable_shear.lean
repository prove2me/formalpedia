-- Prove2me | Theorems.hex_db.hex_94.Thm_GlobalTheory_GaussMean_Trunc_integrable_shear
-- name    : GlobalTheory.GaussMean.Trunc.integrable_shear
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:44:50.934153+00:00
-- url     : https://prove2.me/theorems/db941182-f784-4c59-a86b-c384a35fece6
-- title:
--   Trunc: integrable shear
-- statement:
--   The Trunc construction uses the integrable shear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTruncatedGaussiansWithDensities.lean#L82-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTruncatedGaussiansWithDensities.lean#L82-L90

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
import Definitions.hex_ef.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTruncatedGaussiansWithDensities
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.Trunc
open GlobalTheory.GaussMean.Density
variable {g : ℝ → ℝ} (hc : Continuous g) (h0 : ∀ r, 0 ≤ g r) (h1 : ∀ r, g r ≤ Real.exp (-r))
include hc h0 h1

theorem GlobalTheory.GaussMean.Trunc.integrable_shear {n : ℕ} (ε : Fin n → Bool) (s : Bool) : Integrable (fun p : (Fin n → ℂ) × ℝ =>
    prodFun g p.1 * (Set.Ioi (0 : ℝ)).indicator g (sgn ℝ s * (p.2 - qEps ε p.1))) (volume.prod volume) := by sorry
