-- Prove2me | Theorems.hex_f2.hex_ab.Thm_GlobalTheory_T_totalMass_integralLattices_bounded_det_line
-- name    : GlobalTheory.T.totalMass_integralLattices_bounded_det_line
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:37:30.167747+00:00
-- url     : https://prove2.me/theorems/f2ab3c32-2d3c-54ee-8bba-a3647fe13469
-- title:
--   T: total Mass integral Lattices bounded det line
-- statement:
--   The T construction uses the total Mass integral Lattices bounded det line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TotalMassIntegralLatticesBoundedDetLineStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TotalMassIntegralLatticesBoundedDetLineStatement.lean#L9-L10

import Mathlib
import Definitions.hex_d4.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TotalMassIntegralLatticesBoundedDetLine
import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TotalMassIntegralLatticesBoundedDetLineStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.totalMass_integralLattices_bounded_det_line : MaxMass → ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K), IsCMUnram K → h.IsSymm → PD h → Module.finrank K V = 1 → ∀ (V₁ : Type) [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁] [Module (𝓞 K) V₁] [IsScalarTower (𝓞 K) K V₁] (h₁ : V₁ →ₗ⋆[K] V₁ →ₗ[K] K) (I₁ : Submodule (𝓞 K) V₁), h₁.IsSymm → IsOrthoLattice h₁ I₁ 1 → ∀ X : ℕ, 1 ≤ X → ∑ n ∈ Finset.Icc 1 (X ^ 2), orbMass (isom h) (latsDisc (R := 𝓞 K) h n) ≤ ENNReal.ofReal (mass h₁ I₁ * (X : ℝ) ^ (2 + Real.logb 2 (fDeg K))) := by sorry
