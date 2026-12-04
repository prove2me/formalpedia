-- Prove2me | Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Per_DirectSumHT_finrank_split
-- name    : GlobalTheory.Per.DirectSumHT.finrank_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:16:17.173998+00:00
-- url     : https://prove2.me/theorems/e3a47491-a6c3-58bf-aa52-28c2738180bf
-- title:
--   Direct Sum HT: finrank split
-- statement:
--   The Direct Sum HT construction uses the finrank split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DirectSumDeRhamCrystallineJumpsAdd.lean#L14-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DirectSumDeRhamCrystallineJumpsAdd.lean#L14-L42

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

theorem GlobalTheory.Per.DirectSumHT.finrank_split {L A A₁ A₂ : Type} [Field L] [AddCommGroup A] [Module L A] [AddCommGroup A₁] [Module L A₁]
    [AddCommGroup A₂] [Module L A₂] (i₁ : A₁ →ₗ[L] A) (i₂ : A₂ →ₗ[L] A) (p₁ : A →ₗ[L] A₁) (p₂ : A →ₗ[L] A₂)
    (h11 : ∀ x, p₁ (i₁ x) = x) (h22 : ∀ x, p₂ (i₂ x) = x) (h12 : ∀ x, p₁ (i₂ x) = 0) (h21 : ∀ x, p₂ (i₁ x) = 0)
    (hs : ∀ x, i₁ (p₁ x) + i₂ (p₂ x) = x)
    (S : Submodule L A) (S₁ : Submodule L A₁) (S₂ : Submodule L A₂)
    [FiniteDimensional L S₁] [FiniteDimensional L S₂]
    (a₁ : ∀ x ∈ S₁, i₁ x ∈ S) (a₂ : ∀ x ∈ S₂, i₂ x ∈ S) (b₁ : ∀ x ∈ S, p₁ x ∈ S₁) (b₂ : ∀ x ∈ S, p₂ x ∈ S₂) :
    finrank L S = finrank L S₁ + finrank L S₂ := by sorry
