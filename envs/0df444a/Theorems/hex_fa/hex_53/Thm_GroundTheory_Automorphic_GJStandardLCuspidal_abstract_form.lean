-- Prove2me | Theorems.hex_fa.hex_53.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_abstract_form
-- name    : GroundTheory.Automorphic.GJStandardLCuspidal.abstract_form
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:29:49.768631+00:00
-- url     : https://prove2.me/theorems/fa53d9f2-d9e5-5c34-94cc-1ff2c300a82c
-- title:
--   GJStandard LCuspidal: abstract form
-- statement:
--   The GJStandard LCuspidal construction uses the abstract form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L32-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L32-L51

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.HeckeAlgebra
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJStandardLCuspidal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {K : Subgroup G} (hKc : IsCompact (K : Set G)) (hKo : IsOpen (K : Set G))
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}

theorem GroundTheory.Automorphic.GJStandardLCuspidal.abstract_form {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (B : V →ₗ[ℂ] H)
    (hinv : ∀ x u w, inner ℂ (B (ρ x u)) (B (ρ x w)) = inner ℂ (B u) (B w))
    (ξ : V) (N : ℂ) (hN : inner ℂ (B ξ) (B ξ) = N) (hN0 : N ≠ 0) :
    ∃ ℓ : Module.Dual ℂ V,
      (∀ K' : Subgroup G, ξ ∈ fixedVectors ρ K' → ℓ ∈ fixedVectors (Representation.dual ρ) K') ∧
      ℓ ξ = 1 ∧ ∀ u, ℓ u * N = inner ℂ (B ξ) (B u) := by sorry
