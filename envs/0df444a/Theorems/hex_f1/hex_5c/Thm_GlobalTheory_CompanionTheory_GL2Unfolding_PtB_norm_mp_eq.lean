-- Prove2me | Theorems.hex_f1.hex_5c.Thm_GlobalTheory_CompanionTheory_GL2Unfolding_PtB_norm_mp_eq
-- name    : GlobalTheory.CompanionTheory.GL2Unfolding.PtB.norm_mp_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:16:46.467517+00:00
-- url     : https://prove2.me/theorems/f15c2868-fbdb-505c-94c7-644d998e2496
-- title:
--   Pt B: norm mp eq
-- statement:
--   The Pt B construction uses the norm mp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OuterZetaIntegrandBound.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OuterZetaIntegrandBound.lean#L20-L23

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_1e.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTemperedBoundDetOne
import Definitions.hex_5f.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegrandEqIteratedIntegral
import Definitions.hex_91.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OuterZetaIntegrandBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GL2Unfolding.PtB
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2Unfolding.PtB.norm_mp_eq (a : Fˣ) (z : ℂ) : ‖mp a z‖ = (modulus (a : F) : ℝ) ^ z.re := by sorry
