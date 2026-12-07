-- Prove2me | Theorems.hex_e2.hex_ad.Thm_GlobalTheory_FrobChainSeries_chain_dvd
-- name    : GlobalTheory.FrobChainSeries.chain_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:48:16.150223+00:00
-- url     : https://prove2.me/theorems/e2ad4fca-4e5b-5bb4-be0f-acbfb672bc90
-- title:
--   Frob Chain Series: chain dvd
-- statement:
--   The Frob Chain Series construction uses the chain dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCompatiblePowerSeriesValue.lean#L25-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCompatiblePowerSeriesValue.lean#L25-L38

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_bc.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompatiblePowerSeriesValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.FrobChainSeries
open Finset
variable {A R : Type*} [CommRing A] [CommRing R]

theorem GlobalTheory.FrobChainSeries.chain_dvd (φ : A →+* A) (hφ : Function.Bijective φ) (ι : R →+* A) (hι : ∀ c, φ (ι c) = ι c)
    (ω y : ℕ → A) (c : ℕ → R) (hω : ∀ n, φ (ω (n + 1)) = ω n) (hy : ∀ n, φ (y (n + 1)) = y n)
    (h0 : ∀ M, ω 0 ^ M ∣ y 0 - ∑ j ∈ range M, ι (c j) * ω 0 ^ j) :
    ∀ n M, ω n ^ M ∣ y n - ∑ j ∈ range M, ι (c j) * ω n ^ j := by sorry
