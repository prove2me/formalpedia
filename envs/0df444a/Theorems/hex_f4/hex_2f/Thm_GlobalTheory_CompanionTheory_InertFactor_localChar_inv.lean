-- Prove2me | Theorems.hex_f4.hex_2f.Thm_GlobalTheory_CompanionTheory_InertFactor_localChar_inv
-- name    : GlobalTheory.CompanionTheory.InertFactor.localChar_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:52:51.988045+00:00
-- url     : https://prove2.me/theorems/f42fa8a8-2e5d-50f3-8482-c8c20ce8192f
-- title:
--   Inert Factor: local Char inv
-- statement:
--   The Inert Factor construction uses the local Char inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LfVInert.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LfVInert.lean#L65-L67

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_6b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularGroup
import Definitions.hex_56.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitOrInertOfUnramified
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LfVInert
import Theorems.hex_75.hex_07.Thm_GlobalTheory_CompanionTheory_UnramifiedGammaFactor_localChar_inv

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertFactor
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.InertFactor.localChar_inv (c : HeckeCharacter K) (w : PlK K) : localChar c⁻¹ w = (localChar c w)⁻¹ := by sorry
