-- Prove2me | Theorems.hex_e7.hex_c4.Thm_GlobalTheory_LKTrip_LevelExists_t2Space_tensor_rat_finite_algebra_moduleTopology
-- name    : GlobalTheory.LKTrip.LevelExists.t2Space_tensor_rat_finite_algebra_moduleTopology
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:09:37.165185+00:00
-- url     : https://prove2.me/theorems/e7c4b04b-0d16-4a32-a323-9474fd07542d
-- title:
--   Level Exists: t2 Space tensor rat finite algebra module Topology
-- statement:
--   The Level Exists construction uses the t2 Space tensor rat finite algebra module Topology property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/T2SpaceTensorRatFiniteAlgebraModuleTopology.lean#L165-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/T2SpaceTensorRatFiniteAlgebraModuleTopology.lean#L165-L171

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
open GlobalTheory.LKTrip.LevelExists
variable (R : Type) [CommRing R] [Algebra ℚ R] [TopologicalSpace R] [IsTopologicalRing R]
  (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.LKTrip.LevelExists.t2Space_tensor_rat_finite_algebra_moduleTopology [T2Space R] (A : Type) [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] :
    @T2Space (R ⊗[ℚ] A) (moduleTopology R (R ⊗[ℚ] A)) := by sorry
