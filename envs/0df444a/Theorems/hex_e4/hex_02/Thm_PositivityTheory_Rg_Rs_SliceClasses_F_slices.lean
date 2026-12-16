-- Prove2me | Theorems.hex_e4.hex_02.Thm_PositivityTheory_Rg_Rs_SliceClasses_F_slices
-- name    : PositivityTheory.Rg.Rs.SliceClasses.F_slices
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T17:10:22.096559+00:00
-- url     : https://prove2.me/theorems/e402fd9c-0789-59db-b515-892f47e0acf7
-- title:
--   Slice Classes: F slices
-- statement:
--   The Slice Classes construction uses the F slices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSliceF.lean#L74-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSliceF.lean#L74-L163

import Definitions.hex_95.hex_c4.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceD
import Definitions.hex_3e.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermFiniteOfSmaller
import Definitions.hex_4d.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CofiniteOfCapelliMonic
import Definitions.hex_04.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermCofiniteIdealTransfer
import Definitions.hex_f9.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementB
import Definitions.hex_cf.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLeftInvariantOfIsAutForm
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_b2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLExistsLocalComponent
import Definitions.hex_0c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteLeOfClosureClasses
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_34.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin PositivityTheory.Affgl
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.SliceClasses
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
variable {r s : ℕ}

theorem PositivityTheory.Rg.Rs.SliceClasses.F_slices (V : Submodule ℂ (Sm E (r + s))) (hV : IsDiscrete V) (T : Sm E (r + s) →ₗ[ℂ] Sm E (r + s))
    (hequiv : ∀ o, ∀ φ ∈ V, T (act o φ) = act o (T φ)) (τs : Finset ℝ) (a : ℝ → ℂ)
    (hTval : ∀ φ ∈ V, ∀ g, (T φ).1 g = ∑ t ∈ τs, a t * An.ctn r φ.1 (aT E (r + s) r t * g))
    (φ : Sm E (r + s)) (hφ : φ ∈ V) (k : Kinf E (r + s)) (g : GL (Fin (r + s)) (Af E)) :
    (∀ m₂, ∃ ψ : Sm E r, IsAutForm ψ ∧ ∀ m₁, ψ.1 m₁ =
      (T φ).1 (lev (Ad E) r s (m₁, m₂) * (infGL E (r + s) (Unitary.toUnits k) * finGL E (r + s) g))) ∧
    (∀ m₁, ∃ ψ : Sm E s, IsAutForm ψ ∧ ∀ m₂, ψ.1 m₂ =
      (T φ).1 (lev (Ad E) r s (m₁, m₂) * (infGL E (r + s) (Unitary.toUnits k) * finGL E (r + s) g))) := by sorry
