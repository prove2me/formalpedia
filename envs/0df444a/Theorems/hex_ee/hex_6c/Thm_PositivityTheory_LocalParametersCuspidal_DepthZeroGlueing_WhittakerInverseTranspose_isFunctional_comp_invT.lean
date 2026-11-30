-- Prove2me | Theorems.hex_ee.hex_6c.Thm_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_WhittakerInverseTranspose_isFunctional_comp_invT
-- name    : PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.WhittakerInverseTranspose.isFunctional_comp_invT
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:14:39.647048+00:00
-- url     : https://prove2.me/theorems/ee6c0463-1dbd-5ff9-86ca-2a5a4239cc0e
-- title:
--   Whittaker Inverse Transpose: is Functional comp inv T
-- statement:
--   The Whittaker Inverse Transpose construction uses the is Functional comp inv T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/WhittakerSupportTildeOf.lean#L158-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/WhittakerSupportTildeOf.lean#L158-L196

import Mathlib
import Definitions.hex_bd.hex_2c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroCuspidalLL_1bce63c678141676
import Definitions.hex_1c.hex_6c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_IsLevelOne
import Definitions.hex_62.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_SuperDiagUSingle
import Definitions.hex_41.hex_d5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_WhittakerSupportTildeOf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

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

theorem PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.WhittakerInverseTranspose.isFunctional_comp_invT {N : ℕ} (ψ : AddChar k Circle) (ρ : Representation ℂ (GL (Fin N) k) V)
    (l : Module.Dual ℂ V) (hl : IsFunctional ψ ρ l) :
    IsFunctional ψ⁻¹ (ρ.comp (GlobalTheory.CuspRep.invT N k)) (l ∘ₗ ρ (longElt N k)) := by sorry
