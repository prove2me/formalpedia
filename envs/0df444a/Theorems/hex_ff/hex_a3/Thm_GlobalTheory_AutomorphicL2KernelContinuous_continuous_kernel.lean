-- Prove2me | Theorems.hex_ff.hex_a3.Thm_GlobalTheory_AutomorphicL2KernelContinuous_continuous_kernel
-- name    : GlobalTheory.AutomorphicL2KernelContinuous.continuous_kernel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:27:18.66026+00:00
-- url     : https://prove2.me/theorems/ffa32221-73dc-526f-86c7-2492836e03e2
-- title:
--   Automorphic L2 Kernel Continuous: continuous kernel
-- statement:
--   The Automorphic L2 Kernel Continuous construction uses the continuous kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelLocallyFiniteContinuous.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelLocallyFiniteContinuous.lean#L27-L32

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_52.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLocallyFiniteContinuous
import Theorems.hex_bb.hex_63.Thm_Formalism_L2_Theta_PhiYupTied_kernel
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.AutomorphicL2Unitary Topology
open GlobalTheory GlobalTheory.AutomorphicL2KernelContinuous
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {Γ : Subgroup G} [DiscreteTopology Γ] {f : G → ℂ}

theorem GlobalTheory.AutomorphicL2KernelContinuous.continuous_kernel [LocallyCompactSpace G] (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous fun p : G × G => kernel Γ f p.1 p.2 := by sorry
