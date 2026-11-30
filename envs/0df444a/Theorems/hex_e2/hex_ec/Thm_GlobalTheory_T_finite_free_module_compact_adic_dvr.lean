-- Prove2me | Theorems.hex_e2.hex_ec.Thm_GlobalTheory_T_finite_free_module_compact_adic_dvr
-- name    : GlobalTheory.T.finite_free_module_compact_adic_dvr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:11:06.075487+00:00
-- url     : https://prove2.me/theorems/e2ec2a12-7c66-4313-a7fe-f723e1c837ba
-- title:
--   T: finite free module compact adic dvr
-- statement:
--   The T construction uses the finite free module compact adic dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteFreeModuleCompactAdicDvrStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteFreeModuleCompactAdicDvrStatement.lean#L5-L6

import Mathlib
import Definitions.hex_61.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteFreeModuleCompactAdicDvr
import Mathlib
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteFreeModuleCompactAdicDvrStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_free_module_compact_adic_dvr : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O], IsAdic (IsLocalRing.maximalIdeal O) → ∀ {M : Type} [AddCommGroup M] [Module O M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul O M] [T2Space M] [Module.Free O M] [Module.Finite O M] (ϖ : O), Irreducible ϖ → CompactSpace M ∧ IsOpen (LinearMap.range (LinearMap.lsmul O M ϖ) : Set M) ∧ Topology.IsClosedEmbedding (fun m : M => ϖ • m) := by sorry
