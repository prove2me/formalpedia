-- Prove2me | Theorems.hex_df.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Univ_QuotLat_mem_of_mem_span
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Univ.QuotLat.mem_of_mem_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:07:20.521722+00:00
-- url     : https://prove2.me/theorems/df15c6b9-375c-40de-9149-8327d7c03aa2
-- title:
--   Quot Lat: mem of mem span
-- statement:
--   The Quot Lat construction uses the mem of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsotropicQuotientStructure.lean#L108-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsotropicQuotientStructure.lean#L108-L127

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_14.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_QuotientLatticeByIsotropicSubmoduleStatement
import Definitions.hex_4e.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsBasisSubsetOfSaturatedSubmoduleStatement
import Definitions.hex_60.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentRealPeriodsBasisStatement
import Definitions.hex_f7.hex_87.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MemSpanOfRealCombinationPeriodsStatement
import Definitions.hex_d5.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentComplexOfRealHermitianStatement
import Definitions.hex_bd.hex_98.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsHermitianOrthogonalProjectionStatement
import Definitions.hex_c9.hex_33.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsRealOrthogonalProjectionOfRealGramStatement
import Definitions.hex_7d.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPosDefFormOnQuotientStatement
import Definitions.hex_26.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsDescendedRingHomOnQuotientStatement
import Definitions.hex_cf.hex_26.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeQuotientCompatStatement
import Definitions.hex_39.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicQuotientStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Univ GlobalTheory.CompanionTheory.Ar.Cusp.Univ.QuotLat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Univ.QuotLat.mem_of_mem_span (R : RiemLat E g Λ) {I : Submodule (𝓞 E) Λ} {k n : ℕ} (b : Module.Basis (Fin n) ℤ Λ)
    (f : Fin k → Fin n) (hf : Function.Injective f)
    (hI : ∀ v, v ∈ I ↔ v ∈ Submodule.span ℤ (Set.range fun i => b (f i))) (hiso : IsIsoSub R.form I)
    {x : Λ} (hx : ∀ v ∈ I, R.form x v = 0) (hs : R.P x ∈ Submodule.span ℂ (R.P '' I)) : x ∈ I := by sorry
