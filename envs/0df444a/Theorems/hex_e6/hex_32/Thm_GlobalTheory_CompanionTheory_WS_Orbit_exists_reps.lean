-- Prove2me | Theorems.hex_e6.hex_32.Thm_GlobalTheory_CompanionTheory_WS_Orbit_exists_reps
-- name    : GlobalTheory.CompanionTheory.WS.Orbit.exists_reps
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:09:52.812253+00:00
-- url     : https://prove2.me/theorems/e63223ca-e248-5ac7-9231-88dd378a4905
-- title:
--   Orbit: exists reps
-- statement:
--   The Orbit construction uses the exists reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeAnnulusCosetDecomposition.lean#L104-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeAnnulusCosetDecomposition.lean#L104-L131

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_72.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeAnnulusCosetDecomposition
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS GlobalTheory.CompanionTheory.WS.Orbit
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.WS.Orbit.exists_reps (n : ℤ) (x : F × F) :
    ∃ s : Finset Fˣ, (∀ t ∈ s, t ∈ unitFiltrationUnits F 0) ∧
      (∀ t ∈ unitFiltrationUnits F 0, ∃ t' ∈ s, ((t : F) - t') • x ∈ Ln F n) ∧
      ∀ t ∈ s, ∀ t' ∈ s, ((t : F) - t') • x ∈ Ln F n → t = t' := by sorry
