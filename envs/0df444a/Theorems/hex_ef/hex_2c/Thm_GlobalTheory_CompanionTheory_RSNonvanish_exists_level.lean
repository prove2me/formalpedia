-- Prove2me | Theorems.hex_ef.hex_2c.Thm_GlobalTheory_CompanionTheory_RSNonvanish_exists_level
-- name    : GlobalTheory.CompanionTheory.RSNonvanish.exists_level
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:23:53.532745+00:00
-- url     : https://prove2.me/theorems/ef2ce5e5-0317-4e73-af8a-19e33db5b4cb
-- title:
--   RSNonvanish: exists level
-- statement:
--   The RSNonvanish construction uses the exists level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalNonvanishing.lean#L397-L421
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalNonvanishing.lean#L397-L421

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a7.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSNonvanish
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RSNonvanish.exists_level {c : Fˣ →* ℂˣ} (hc : Continuous c) (U : OpenSubgroup (GL (Fin 2) F)) :
    ∃ L : ℕ, 1 ≤ L ∧ (∀ u ∈ (SU (L : ℤ) : Set Fˣ), c u = 1) ∧ (∀ γ ∈ valBall F (L : ℤ), low γ ∈ U) ∧
      ∀ u ∈ (SU (L : ℤ) : Set Fˣ), (dg2 u 1 : GL (Fin 2) F) ∈ U := by sorry
