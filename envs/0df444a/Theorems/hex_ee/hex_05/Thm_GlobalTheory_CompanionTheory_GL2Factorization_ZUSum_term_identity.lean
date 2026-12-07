-- Prove2me | Theorems.hex_ee.hex_05.Thm_GlobalTheory_CompanionTheory_GL2Factorization_ZUSum_term_identity
-- name    : GlobalTheory.CompanionTheory.GL2Factorization.ZUSum.term_identity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:50:04.726035+00:00
-- url     : https://prove2.me/theorems/ee0538c4-2086-5d96-9485-4b33079b5c91
-- title:
--   ZUSum: term identity
-- statement:
--   The ZUSum construction uses the term identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedRankinSelbergEqLFactor.lean#L17-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedRankinSelbergEqLFactor.lean#L17-L37

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_ec.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_CauchyVariationInequality
import Definitions.hex_45.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedRankinSelbergEqLFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.ZUSum
open scoped NNReal

theorem GlobalTheory.CompanionTheory.GL2Factorization.ZUSum.term_identity (q : ℕ) (hq : q ≠ 0) (r : ℂ) (hr : r = ((NNReal.sqrt (q : ℝ≥0) : ℝ) : ℂ))
    (s : ℂ) (m n : ℕ) :
    (q : ℂ) ^ (-((m : ℤ) + (n : ℤ))) * r ^ (-(m : ℤ)) * ((q : ℂ) ^ (-(m : ℂ) * (s - 3 / 2))) *
        ((q : ℂ) ^ (-(n : ℂ) * (2 * s - 1))) = ((q : ℂ) ^ (-s)) ^ (m + 2 * n) := by sorry
