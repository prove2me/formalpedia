-- Prove2me | Theorems.hex_fe.hex_bd.Thm_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_WhittakerInverseTranspose_whittaker_support_tilde_of
-- name    : PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.WhittakerInverseTranspose.whittaker_support_tilde_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:14:54.581716+00:00
-- url     : https://prove2.me/theorems/febdf93a-8e2c-55c4-8f61-016fede7a4f7
-- title:
--   Whittaker Inverse Transpose: whittaker support tilde of
-- statement:
--   The Whittaker Inverse Transpose construction uses the whittaker support tilde of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/WhittakerSupportTildeOf.lean#L214-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/WhittakerSupportTildeOf.lean#L214-L225

import Mathlib
import Definitions.hex_bd.hex_2c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroCuspidalLL_1bce63c678141676
import Definitions.hex_1c.hex_6c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_IsLevelOne
import Definitions.hex_62.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_SuperDiagUSingle
import Definitions.hex_41.hex_d5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_WhittakerSupportTildeOf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Whittaker
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.LocalParametersCuspidal PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option linter.unusedSectionVars false
open PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.WhittakerInverseTranspose
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.WhittakerInverseTranspose.whittaker_support_tilde_of {m : ℕ}
    (hA1 : ∀ (π : IrrRep (GL (Fin (m + 1)) k)), IsCuspidal π.ρ → ∀ (ψ : AddChar k Circle), IsLevelOne ψ →
      ∀ (l : Module.Dual ℂ π.V), IsFunctional ψ π.ρ l → ∀ v ∈ fixed π.ρ (KOne k (Fin (m + 1))),
        ∀ g : GL (Fin m) k, l (π.ρ (corner g) v) ≠ 0 → valuation k ((GeneralLinearGroup.det g : kˣ) : k) = 1)
    (π : IrrRep (GL (Fin (m + 1)) k)) (hπ : IsCuspidal π.ρ)
    (ψ : AddChar k Circle) (hψ : IsLevelOne ψ) (l : Module.Dual ℂ π.V) (hl : IsFunctional ψ π.ρ l)
    (v : π.V) (hv : v ∈ fixed π.ρ (KOne k (Fin (m + 1)))) (g : GL (Fin m) k)
    (hg : l (π.ρ (tilde (corner g)) v) ≠ 0) : valuation k ((GeneralLinearGroup.det g : kˣ) : k) = 1 := by sorry
