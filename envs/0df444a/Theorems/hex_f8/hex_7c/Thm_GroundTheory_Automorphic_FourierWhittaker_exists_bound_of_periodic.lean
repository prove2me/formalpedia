-- Prove2me | Theorems.hex_f8.hex_7c.Thm_GroundTheory_Automorphic_FourierWhittaker_exists_bound_of_periodic
-- name    : GroundTheory.Automorphic.FourierWhittaker.exists_bound_of_periodic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:10:20.706828+00:00
-- url     : https://prove2.me/theorems/f87cfde3-e81d-418b-a101-4e745069eea9
-- title:
--   Fourier Whittaker: exists bound of periodic
-- statement:
--   The Fourier Whittaker construction uses the exists bound of periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AdelicCharPairTorusPtSingle.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AdelicCharPairTorusPtSingle.lean#L18-L25

import Mathlib
import Definitions.hex_aa.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AlgebraMapIntegerMemIntegralFiniteAdeles
import Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain
  Module
open scoped NumberField.AdeleRing FourierTransform Real
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

theorem GroundTheory.Automorphic.FourierWhittaker.exists_bound_of_periodic {f : (ι → 𝔸[K]) → ℂ} (hc : Continuous f)
    (hper : ∀ ξ ∈ vecLattice K ι, ∀ x, f (ξ + x) = f x) : ∃ C, ∀ x, ‖f x‖ ≤ C := by sorry
