-- Prove2me | Theorems.hex_e6.hex_26.Thm_GlobalTheory_LBC_Model_exists_small_stable
-- name    : GlobalTheory.LBC.Model.exists_small_stable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:44:30.954805+00:00
-- url     : https://prove2.me/theorems/e6265434-e416-5fbf-80f0-1d8cc308f582
-- title:
--   Model: exists small stable
-- statement:
--   The Model construction uses the exists small stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsSmallStable.lean#L116-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsSmallStable.lean#L116-L140

import Mathlib
import Definitions.hex_06.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsLevelProjLevelProj
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenNormalisedSubgroupSubset
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_c7.hex_22.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSmallStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open scoped Topology
open GlobalTheory GlobalTheory.LBC GlobalTheory.LBC.Model
variable {k k' : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field k'] [ValuativeRel k'] [TopologicalSpace k'] [IsNonarchimedeanLocalField k'] [Algebra k k']
  [FiniteDimensional k k'] [IsGalois k k']
omit [IsGalois k k'] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LBC.Model.exists_small_stable (hc : ∀ t : k' ≃ₐ[k] k', Continuous t) (s : k' ≃ₐ[k] k') (n : ℕ) (U : Set (GL (Fin n) k'))
    (hU : U ∈ 𝓝 (1 : GL (Fin n) k')) :
    ∃ K : Subgroup (GL (Fin n) k'), IsOpen (K : Set (GL (Fin n) k')) ∧ IsCompact (K : Set (GL (Fin n) k')) ∧
      IsStable s K ∧ (K : Set (GL (Fin n) k')) ⊆ U := by sorry
