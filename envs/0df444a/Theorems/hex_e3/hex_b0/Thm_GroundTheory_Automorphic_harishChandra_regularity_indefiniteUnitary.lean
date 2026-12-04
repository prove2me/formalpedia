-- Prove2me | Theorems.hex_e3.hex_b0.Thm_GroundTheory_Automorphic_harishChandra_regularity_indefiniteUnitary
-- name    : GroundTheory.Automorphic.harishChandra_regularity_indefiniteUnitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:49:09.563879+00:00
-- url     : https://prove2.me/theorems/e3b05290-8b74-4560-bf9a-43549b20070b
-- title:
--   Automorphic: harish Chandra regularity indefinite Unitary
-- statement:
--   The Automorphic construction uses the harish Chandra regularity indefinite Unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity.lean#L430-L443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity.lean#L430-L443

import Mathlib
import Definitions.hex_b9.hex_31.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_ContDiffCompCoordEquiv
import Definitions.hex_30.hex_91.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_ExpChart
import Definitions.hex_26.hex_af.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_ExpHaar
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_97.hex_39.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoelliptic
import Definitions.hex_df.hex_1b.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticParametrix
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_e9.hex_57.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Sobolev Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open Matrix
open scoped Matrix.Norms.L2Operator

theorem GroundTheory.Automorphic.harishChandra_regularity_indefiniteUnitary (p q : ℕ)
    [MeasurableSpace (indefiniteUnitaryGroup p q)] [BorelSpace (indefiniteUnitaryGroup p q)]
    (μ : Measure (indefiniteUnitaryGroup p q)) [μ.IsHaarMeasure]
    {f : indefiniteUnitaryGroup p q → ℂ}
    (hf : (isExpLieAlgebra_indefiniteUnitary p q).IsSmoothFun f)
    (hK : IsExpLieAlgebra.IsRightKFinite (maxCompact (indefiniteUnitaryGroup p q)) f)
    (hZ : (isExpLieAlgebra_indefiniteUnitary p q).IsZFinite ⟨f, hf⟩) :
    (∀ g, AnalyticAt ℝ (fun Y => f (g * (isExpLieAlgebra_indefiniteUnitary p q).expG Y)) 0) ∧
    ∀ U ∈ 𝓝 (1 : indefiniteUnitaryGroup p q), ∃ α : indefiniteUnitaryGroup p q → ℂ,
      (letI := (isExpLieAlgebra_indefiniteUnitary p q).chartedSpace;
        ContMDiff 𝓘(ℝ, indefiniteUnitaryLieAlgebra p q) 𝓘(ℝ, ℂ) ∞ α) ∧
      HasCompactSupport α ∧ tsupport α ⊆ U ∧ ∀ g, f g = ∫ y, f (g * y⁻¹) * α y ∂μ := by sorry
