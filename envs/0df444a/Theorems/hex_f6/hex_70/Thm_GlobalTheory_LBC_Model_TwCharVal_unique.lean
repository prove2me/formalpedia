-- Prove2me | Theorems.hex_f6.hex_70.Thm_GlobalTheory_LBC_Model_TwCharVal_unique
-- name    : GlobalTheory.LBC.Model.TwCharVal_unique
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:40:48.295507+00:00
-- url     : https://prove2.me/theorems/f670a36c-0b39-57f7-b6b5-4a9c254667c7
-- title:
--   Model: Tw Char Val unique
-- statement:
--   The Model construction uses the Tw Char Val unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsSmallStable.lean#L230-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsSmallStable.lean#L230-L237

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
  {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LBC.Model.TwCharVal_unique [FiniteDimensional k k'] (hc : ∀ t : k' ≃ₐ[k] k', Continuous t) {s : k' ≃ₐ[k] k'}
    {P : Representation ℂ (GL (Fin n) k') W} (hP : IsSmooth P) {I : W →ₗ[ℂ] W} {g : GL (Fin n) k'} {c c' : ℂ}
    (h : TwCharVal k s P I g c) (h' : TwCharVal k s P I g c') : c = c' := by sorry
