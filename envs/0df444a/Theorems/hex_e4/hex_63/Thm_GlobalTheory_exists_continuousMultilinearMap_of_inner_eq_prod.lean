-- Prove2me | Theorems.hex_e4.hex_63.Thm_GlobalTheory_exists_continuousMultilinearMap_of_inner_eq_prod
-- name    : GlobalTheory.exists_continuousMultilinearMap_of_inner_eq_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:51:21.379851+00:00
-- url     : https://prove2.me/theorems/e463e011-815a-5570-a6df-53779c4b5974
-- title:
--   Global Theory: exists continuous Multilinear Map of inner eq prod
-- statement:
--   The Global Theory construction uses the exists continuous Multilinear Map of inner eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEquivariantMultilinearOfMatrixCoeffEqUnita.lean#L99-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEquivariantMultilinearOfMatrixCoeffEqUnita.lean#L99-L138

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_b0.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivariantMultilinearOfMatrixCoeffEqUnita
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory

theorem GlobalTheory.exists_continuousMultilinearMap_of_inner_eq_prod {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type}
    [∀ τ, NormedAddCommGroup (H τ)] [∀ τ, InnerProductSpace ℂ (H τ)]
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : ι → Type} (e : ∀ τ, A τ → H τ) (f : (∀ τ, A τ) → K) (c : ℝ)
    (hd : ∀ τ, Dense (Submodule.span ℂ (Set.range (e τ)) : Set (H τ)))
    (hf : ∀ a b, ⟪f a, f b⟫_ℂ = (c : ℂ) * ∏ τ, ⟪e τ (a τ), e τ (b τ)⟫_ℂ) :
    ∃ Φ : ContinuousMultilinearMap ℂ H K, ∀ y, Φ y ∈ closure (Submodule.span ℂ (Set.range f) : Set K) ∧
      ∀ a, ⟪f a, Φ y⟫_ℂ = (c : ℂ) * ∏ τ, ⟪e τ (a τ), y τ⟫_ℂ := by sorry
