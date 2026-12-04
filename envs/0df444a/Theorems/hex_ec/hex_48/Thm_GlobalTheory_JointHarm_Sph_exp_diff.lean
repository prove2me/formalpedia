-- Prove2me | Theorems.hex_ec.hex_48.Thm_GlobalTheory_JointHarm_Sph_exp_diff
-- name    : GlobalTheory.JointHarm.Sph.exp_diff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:09:19.323292+00:00
-- url     : https://prove2.me/theorems/ec485bbc-9589-5a7a-9c4f-2f157d5b3444
-- title:
--   Sph: exp diff
-- statement:
--   The Sph construction uses the exp diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowestWeightMatrixCoefficientDependsOnWeight.lean#L132-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowestWeightMatrixCoefficientDependsOnWeight.lean#L132-L136

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_02.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompComplexifiedMaxCompact
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_9b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestWeightMatrixCoefficientDependsOnWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.MainNotions.S GlobalTheory.JointHarm
noncomputable section
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.Sph
variable {n : ℕ} {ε : Fin n → Bool} {μ : Fin n → ℝ}
open scoped Matrix.Norms.Operator

theorem GlobalTheory.JointHarm.Sph.exp_diff (H : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    Differentiable ℂ fun z : ℂ => NormedSpace.exp (z • H) i j := by sorry
