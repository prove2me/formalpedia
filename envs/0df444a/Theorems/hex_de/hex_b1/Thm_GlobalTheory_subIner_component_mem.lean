-- Prove2me | Theorems.hex_de.hex_b1.Thm_GlobalTheory_subIner_component_mem
-- name    : GlobalTheory.subIner_component_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:43:35.977147+00:00
-- url     : https://prove2.me/theorems/deb1dece-4450-4000-ac6f-068281905fc2
-- title:
--   Global Theory: sub Iner component mem
-- statement:
--   The Global Theory construction uses the sub Iner component mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaThroughOfIsSubFam.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaThroughOfIsSubFam.lean#L12-L22

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_0f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EigenvectorMemOfSumMem
import Definitions.hex_d2.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaThroughOfIsSubFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module TensorProduct GlobalTheory.Pass
noncomputable section
open GlobalTheory

theorem GlobalTheory.subIner_component_mem {L Y I α : Type} [Field L] [AddCommGroup Y] [Module L Y]
    (T : I → Y →ₗ[L] Y) (χ : α → I → L) (hχ : Function.Injective χ) (U : Submodule L Y)
    (hU : ∀ g, ∀ y ∈ U, T g y ∈ U) (S : Finset α) :
    ∀ y : α → Y, (∀ a ∈ S, ∀ g, T g (y a) = χ a g • y a) → ∑ a ∈ S, y a ∈ U → ∀ a ∈ S, y a ∈ U := by sorry
