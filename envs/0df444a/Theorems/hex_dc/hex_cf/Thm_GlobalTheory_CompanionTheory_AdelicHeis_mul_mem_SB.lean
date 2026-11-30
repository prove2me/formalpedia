-- Prove2me | Theorems.hex_dc.hex_cf.Thm_GlobalTheory_CompanionTheory_AdelicHeis_mul_mem_SB
-- name    : GlobalTheory.CompanionTheory.AdelicHeis.mul_mem_SB
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:46:24.092196+00:00
-- url     : https://prove2.me/theorems/dccfc40e-d326-4076-b118-b50421ceacea
-- title:
--   Adelic Heis: mul mem SB
-- statement:
--   The Adelic Heis construction uses the mul mem SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaDistributionNonzeroAdmissible.lean#L56-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaDistributionNonzeroAdmissible.lean#L56-L64

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct Topology Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicHeis

theorem GlobalTheory.CompanionTheory.AdelicHeis.mul_mem_SB {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {c : R → ℂ}
    (h : IsLocallyConstant c) {κ : Type} [Fintype κ] (y x₁ : κ → R) {g : (κ → R) → ℂ} (hg : g ∈ SB (κ → R)) :
    (fun x => c (x ⬝ᵥ y) * g (x + x₁)) ∈ SB (κ → R) := by sorry
