-- Prove2me | Theorems.hex_e4.hex_45.Thm_GlobalTheory_CompanionTheory_SchurDual_evalAt_inv_schur
-- name    : GlobalTheory.CompanionTheory.SchurDual.evalAt_inv_schur
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:53:15.149867+00:00
-- url     : https://prove2.me/theorems/e4450c74-5b16-5b73-bff4-a486c484fa01
-- title:
--   Schur Dual: eval At inv schur
-- statement:
--   The Schur Dual construction uses the eval At inv schur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchurInverseEqReversedNeg.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchurInverseEqReversedNeg.lean#L81-L83

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_ec.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_CauchyVariationInequality
import Definitions.hex_a1.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchurInverseEqReversedNeg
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SchurDual
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.SchurDual.evalAt_inv_schur (n : ℕ) (z : Fin n → ℂˣ) (l : Fin n → ℤ) :
    evalAt (fun i => (z i)⁻¹) (schur l) = evalAt z (schur (fun i => -l (Fin.rev i))) := by sorry
