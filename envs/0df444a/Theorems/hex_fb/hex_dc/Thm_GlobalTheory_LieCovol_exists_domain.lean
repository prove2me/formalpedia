-- Prove2me | Theorems.hex_fb.hex_dc.Thm_GlobalTheory_LieCovol_exists_domain
-- name    : GlobalTheory.LieCovol.exists_domain
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:31:49.167008+00:00
-- url     : https://prove2.me/theorems/fbdc5f64-cefc-52af-81cc-469d6f047b7f
-- title:
--   Lie Covol: exists domain
-- statement:
--   The Lie Covol construction uses the exists domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentLieLatticeDomainVolumeBound.lean#L163-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentLieLatticeDomainVolumeBound.lean#L163-L277

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_72.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentLieLatticeDomainVolumeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV MeasureTheory
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.LieCovol

theorem GlobalTheory.LieCovol.exists_domain (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (ι : Type) [Fintype ι]
    (τ : ι → (K →+* ℂ)) (hτ : ∀ w : InfinitePlace K, ∃! v, InfinitePlace.mk (τ v) = w) (R : Type) [Fintype R] [DecidableEq R]
    (H : AddSubgroup (R → 𝓞 K)) (hH : H.index ≠ 0) (M : ι → Matrix R R ℂ) (hM : ∀ v, (M v).det = 1)
    (Λ : Submodule ℤ (ι → R → ℂ))
    (hΛ : ∀ c, c ∈ Λ ↔ ∃ x ∈ H, ∀ v, M v *ᵥ c v = fun q => τ v (x q)) :
    ∃ Ω : Set (ι → R → ℂ), MeasurableSet Ω ∧ IsAddFundamentalDomain Λ Ω volume ∧
      volume Ω ≤ ENNReal.ofReal (H.index * (|(discr K : ℝ)| ^ (1 / 2 : ℝ)) ^ Fintype.card R) := by sorry
