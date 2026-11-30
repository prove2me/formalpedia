-- Prove2me | Theorems.hex_f5.hex_98.Thm_GlobalTheory_Mem_An_JacobiMean_mean_PP_le
-- name    : GlobalTheory.Mem.An.JacobiMean.mean_PP_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:45:58.005372+00:00
-- url     : https://prove2.me/theorems/f5988215-bb8d-524d-8333-279246915c2d
-- title:
--   Jacobi Mean: mean PP le
-- statement:
--   The Jacobi Mean construction uses the mean PP le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SquarefreePrimeSumExceptional.lean#L410-L456
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SquarefreePrimeSumExceptional.lean#L410-L456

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

theorem GlobalTheory.Mem.An.JacobiMean.mean_PP_le {m₀ a₀ : ℕ} {X η : ℝ} (f : ℕ → ℝ) (hf : ∀ p, |f p| ≤ 1) (hX : 1 ≤ X) (hη0 : 0 ≤ η) (hη : η ≤ 3)
    (hcard : X ^ ((9 : ℝ) / 10) ≤ ((PP m₀ a₀ X).card : ℝ))
    (h : |∑ p ∈ (Icc 1 ⌊X⌋₊).filter (fun p => p.Prime ∧ p ≡ a₀ [MOD m₀]), f p| ≤
      η * (((Icc 1 ⌊X⌋₊).filter (fun p => p.Prime ∧ p ≡ a₀ [MOD m₀])).card : ℝ)) :
    |(∑ p ∈ PP m₀ a₀ X, f p) / (PP m₀ a₀ X).card| ≤ η + 4 * X ^ (-(2 : ℝ) / 5) := by sorry
