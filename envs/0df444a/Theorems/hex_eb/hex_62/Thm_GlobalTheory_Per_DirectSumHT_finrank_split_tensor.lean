-- Prove2me | Theorems.hex_eb.hex_62.Thm_GlobalTheory_Per_DirectSumHT_finrank_split_tensor
-- name    : GlobalTheory.Per.DirectSumHT.finrank_split_tensor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:10:15.957001+00:00
-- url     : https://prove2.me/theorems/eb62cefc-a27b-56a0-b89e-941ac319181e
-- title:
--   Direct Sum HT: finrank split tensor
-- statement:
--   The Direct Sum HT construction uses the finrank split tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DirectSumDeRhamCrystallineJumpsAdd.lean#L66-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DirectSumDeRhamCrystallineJumpsAdd.lean#L66-L106

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_b4.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndepOnOfInvariant
import Definitions.hex_12.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemMaxUnramifiedOfCrystallineRatio
import Definitions.hex_dc.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatioInvariantInK0
import Definitions.hex_b7.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcretePeriodDeRhamModuleFinrankLe
import Definitions.hex_f0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DirectSumDeRhamCrystallineJumpsAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.DirectSumHT
variable {Qp : Type} [Field Qp] {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    {V' : Type} [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
variable {V₁ : Type} [AddCommGroup V₁] [Module LL V₁] [Module Qp V₁] [IsScalarTower Qp LL V₁]
    {V₂ : Type} [AddCommGroup V₂] [Module LL V₂] [Module Qp V₂] [IsScalarTower Qp LL V₂]

theorem GlobalTheory.Per.DirectSumHT.finrank_split_tensor (R : Type) [AddCommGroup R] [Module Qp R] (e : V ≃ₗ[LL] V₁ × V₂)
    (S : Submodule LL (V ⊗[Qp] R)) (S₁ : Submodule LL (V₁ ⊗[Qp] R)) (S₂ : Submodule LL (V₂ ⊗[Qp] R))
    [FiniteDimensional LL S₁] [FiniteDimensional LL S₂]
    (a₁ : ∀ x ∈ S₁, ext R (e.symm.toLinearMap ∘ₗ LinearMap.inl LL V₁ V₂) x ∈ S)
    (a₂ : ∀ x ∈ S₂, ext R (e.symm.toLinearMap ∘ₗ LinearMap.inr LL V₁ V₂) x ∈ S)
    (b₁ : ∀ x ∈ S, ext R (LinearMap.fst LL V₁ V₂ ∘ₗ e.toLinearMap) x ∈ S₁)
    (b₂ : ∀ x ∈ S, ext R (LinearMap.snd LL V₁ V₂ ∘ₗ e.toLinearMap) x ∈ S₂) :
    finrank LL S = finrank LL S₁ + finrank LL S₂ := by sorry
