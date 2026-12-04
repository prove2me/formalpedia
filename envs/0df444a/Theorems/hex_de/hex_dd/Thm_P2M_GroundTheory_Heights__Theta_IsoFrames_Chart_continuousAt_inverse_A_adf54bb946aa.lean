-- Prove2me | Theorems.hex_de.hex_dd.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuousAt_inverse_A_adf54bb946aa
-- name    : P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuousAt_inverse_A_adf54bb946aa
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:10:08.996476+00:00
-- url     : https://prove2.me/theorems/dedd6f43-2f79-5a63-bf28-98facdb21923
-- title:
--   P2 M Ground Theory Heights  Theta Iso Frames Chart continuous At inverse A adf54bb946aa: P2 M Ground Theory Heights  Theta Iso Frames Chart continuous At inverse A adf54bb946aa
-- statement:
--   The P2 M Ground Theory Heights  Theta Iso Frames Chart continuous At inverse A adf54bb946aa construction uses the P2 M Ground Theory Heights  Theta Iso Frames Chart continuous At inverse A adf54bb946aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/InstSecondCountableTopologyFrameSp.lean#L95-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/InstSecondCountableTopologyFrameSp.lean#L95-L102

import Mathlib
import Definitions.hex_b5.hex_d8.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_Topology
import Definitions.hex_7d.hex_0a.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_IsHermitianForExH
import Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.IsoFrames
open GroundTheory.Heights₂.Theta.IsoFrames.Chart
open Matrix TensorProduct GroundTheory.Automorphic Topology
noncomputable section
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [CommRing R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
attribute [local instance] scTop finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable (hRu : IsOpen {r : R | IsUnit r}) (hRi : ∀ r : R, IsUnit r → ContinuousAt Ring.inverse r)
include hRu hRi

theorem P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuousAt_inverse_A_adf54bb946aa (z : R ⊗[K] E) (hz : IsUnit z) : ContinuousAt Ring.inverse z := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsoFrames».«Chart».«continuousAt_inverse_A» := P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_continuousAt_inverse_A_adf54bb946aa
