-- Prove2me | Theorems.hex_f6.hex_b3.Thm_GlobalTheory_WeakTop_continuous_act_of_orbits
-- name    : GlobalTheory.WeakTop.continuous_act_of_orbits
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:48:22.154895+00:00
-- url     : https://prove2.me/theorems/f6b3180c-5002-5976-9096-6b68bb5003c4
-- title:
--   Weak Top: continuous act of orbits
-- statement:
--   The Weak Top construction uses the continuous act of orbits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWeakTopologyWittTiltTensor.lean#L38-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWeakTopologyWittTiltTensor.lean#L38-L62

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology TensorProduct
open GlobalTheory GlobalTheory.WeakTop
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [Valued K Γ]

theorem GlobalTheory.WeakTop.continuous_act_of_orbits {G : Type} [TopologicalSpace G] (σ : G → (K ≃+* K))
    (hσ : ∀ g x y, Valued.v x < Valued.v y → Valued.v (σ g x) < Valued.v (σ g y))
    (ho : ∀ x, Continuous fun g => σ g x) :
    Continuous fun p : G × K => σ p.1 p.2 := by sorry
