-- Prove2me | Theorems.hex_f8.hex_ea.Thm_PositivityTheory_ThKEnd_Grp_ker_cocompact
-- name    : PositivityTheory.ThKEnd.Grp.ker_cocompact
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:25:23.177613+00:00
-- url     : https://prove2.me/theorems/f8ea48c8-696f-5db6-92fe-cf3ca9bcb262
-- title:
--   Grp: ker cocompact
-- statement:
--   The Grp construction uses the ker cocompact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/KerCocompact.lean#L24-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/KerCocompact.lean#L24-L58

import Mathlib
import Definitions.hex_62.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomain
import Definitions.hex_13.hex_09.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_KerCocompact
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Grp
open MeasureTheory Matrix
open scoped Pointwise ENNReal

theorem PositivityTheory.ThKEnd.Grp.ker_cocompact {F A V V' M M' : Type} [Field F] [CommRing A] [Algebra F A] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [AddCommGroup V'] [Module F V'] [AddCommGroup M] [Module A M] [Module F M] [IsScalarTower F A M]
    [AddCommGroup M'] [Module A M'] [Module F M'] [IsScalarTower F A M'] [TopologicalSpace A] [TopologicalSpace M]
    [ContinuousAdd M] [ContinuousSMul A M] {K : Set A} (hK : IsCompact K) (hc : ∀ a : A, ∃ x : F, a - algebraMap F A x ∈ K)
    {i : V →ₗ[F] M} {i' : V' →ₗ[F] M'} (hb : IsBaseChange A i) (hb' : IsBaseChange A i') (T : V →ₗ[F] V') (TA : M →ₗ[A] M')
    (h : ∀ v, TA (i v) = i' (T v)) :
    ∃ C : Set M, IsCompact C ∧ (∀ x ∈ C, TA x = 0) ∧ ∀ x, TA x = 0 → ∃ v, T v = 0 ∧ x - i v ∈ C := by sorry
