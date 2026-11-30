-- Prove2me | Theorems.hex_df.hex_51.Thm_GlobalTheory_FlagBase_PoissonV_inner_coords
-- name    : GlobalTheory.FlagBase.PoissonV.inner_coords
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:29:06.539139+00:00
-- url     : https://prove2.me/theorems/df5198b5-a82f-512e-99a8-990742a22094
-- title:
--   Poisson V: inner coords
-- statement:
--   The Poisson V construction uses the inner coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PoissonSummationInfinitePlaceGaussianLattice.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PoissonSummationInfinitePlaceGaussianLattice.lean#L58-L65

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_9d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_SummableLatticeExpNegPiMulNormSqDiv
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PoissonSummationInfinitePlaceGaussianLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.FlagBase GlobalTheory.FlagBase.PoissonV
variable (ι κ : Type) [Fintype ι] [Fintype κ]

theorem GlobalTheory.FlagBase.PoissonV.inner_coords (x y : EuclideanSpace ℂ (ι × κ)) :
    ∑ w, (coords ι κ x w ⬝ᵥ star (coords ι κ y w)).re = inner ℝ x y := by sorry
