-- Prove2me | Theorems.hex_ee.hex_33.Thm_GlobalTheory_CompanionTheory_WS_DenInt_continuous_inn
-- name    : GlobalTheory.CompanionTheory.WS.DenInt.continuous_inn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:12:53.483469+00:00
-- url     : https://prove2.me/theorems/ee336970-04e7-50e7-8724-7414f47f5114
-- title:
--   Den Int: continuous inn
-- statement:
--   The Den Int construction uses the continuous inn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableSplitWhittakerDensity.lean#L101-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableSplitWhittakerDensity.lean#L101-L140

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_34.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableSplitWhittakerDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS GlobalTheory.CompanionTheory.WS.DenInt
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WS.DenInt.continuous_inn {χ : AddChar F Circle} (hχ : Continuous χ) {Ψ : F × F → ℂ} (h : IsSB Ψ) :
    Continuous (inn χ Ψ) := by sorry
