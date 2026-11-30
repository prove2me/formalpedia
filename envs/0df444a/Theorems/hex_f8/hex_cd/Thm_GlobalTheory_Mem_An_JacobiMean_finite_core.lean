-- Prove2me | Theorems.hex_f8.hex_cd.Thm_GlobalTheory_Mem_An_JacobiMean_finite_core
-- name    : GlobalTheory.Mem.An.JacobiMean.finite_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:46:47.741662+00:00
-- url     : https://prove2.me/theorems/f8cd53c2-6aaa-5dd6-ae01-7a6f8375f0cc
-- title:
--   Jacobi Mean: finite core
-- statement:
--   The Jacobi Mean construction uses the finite core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SquarefreePrimeSumExceptional.lean#L96-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SquarefreePrimeSumExceptional.lean#L96-L137

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_8e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsJacobiSymEqNegOne
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPrimesResidueGeRpow
import Definitions.hex_ba.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SquarefreePrimeSumExceptional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An GlobalTheory.Mem.An.JacobiMean
open Formalism.HermitianLattices.GL2PrimeSums (Li Emain PP)

theorem GlobalTheory.Mem.An.JacobiMean.finite_core (F : Finset ℕ) (lam N θ : ℕ → ℝ) (φ L L' ρ δ : ℝ) (hφ : 0 < φ) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hL : 0 ≤ L) (hL' : 0 ≤ L') (hl : ∀ b ∈ F, |lam b| ≤ 1) (hθ : ∀ b ∈ F, |θ b| ≤ 1)
    (hs : ∑ b ∈ F, lam b = 0) (hN : ∀ b ∈ F, |φ * N b - (L - θ b * L')| ≤ ρ * (L - θ b * L'))
    (hc : ∑ b ∈ F, lam b * θ b = 0 ∨ L' ≤ δ * L) :
    |∑ b ∈ F, lam b * N b| ≤ (2 * ρ + 4 * δ) * ∑ b ∈ F, N b := by sorry
