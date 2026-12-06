-- Prove2me | Theorems.hex_f5.hex_83.Thm_GlobalTheory_CompanionTheory_PolyDenominator_exists_poly_factor
-- name    : GlobalTheory.CompanionTheory.PolyDenominator.exists_poly_factor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:15:40.450335+00:00
-- url     : https://prove2.me/theorems/f5833614-de13-58b4-8c3c-edd4d8008a92
-- title:
--   Poly Denominator: exists poly factor
-- statement:
--   The Poly Denominator construction uses the exists poly factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinGluing.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinGluing.lean#L49-L52

import Mathlib
import Definitions.hex_42.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_IwasawaUnipotent_IwaU
import Definitions.hex_73.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_GaloisBoundFirst
import Definitions.hex_c0.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinGluing
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set
open PositivityTheory.Rg.SwEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolyDenominator

theorem GlobalTheory.CompanionTheory.PolyDenominator.exists_poly_factor (A : ℂ → ℂ) (hA : Differentiable ℂ A) (hz : ∃ z, A z ≠ 0) {Q : Set ℂ} (hQ : IsCompact Q) :
    ∃ (d : Polynomial ℂ) (u : ℂ → ℂ), d ≠ 0 ∧ Differentiable ℂ u ∧
      (∀ z, A z = d.eval z * u z) ∧ ∀ z ∈ Q, u z ≠ 0 := by sorry
