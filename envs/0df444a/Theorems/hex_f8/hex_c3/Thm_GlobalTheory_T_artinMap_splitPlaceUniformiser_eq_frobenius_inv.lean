-- Prove2me | Theorems.hex_f8.hex_c3.Thm_GlobalTheory_T_artinMap_splitPlaceUniformiser_eq_frobenius_inv
-- name    : GlobalTheory.T.artinMap_splitPlaceUniformiser_eq_frobenius_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:24:02.421551+00:00
-- url     : https://prove2.me/theorems/f8c3f6db-66f1-5a6d-a86e-5370b0590666
-- title:
--   T: artin Map split Place Uniformiser eq frobenius inv
-- statement:
--   The T construction uses the artin Map split Place Uniformiser eq frobenius inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ArtinMapSplitPlaceUniformiserEqFrobeniusInvStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ArtinMapSplitPlaceUniformiserEqFrobeniusInvStatement.lean#L10-L11

import Mathlib
import Definitions.hex_96.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArtinMapSplitPlaceUniformiserEqFrobeniusInv
import Definitions.hex_29.hex_12.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsSplitOfMemAdmissibleConjugatePairPlaces
import Definitions.hex_c6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinPartMulIncAMem
import Definitions.hex_35.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArtinMapSplitPlaceUniformiserEqFrobeniusInvStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.L2.NTheta (IsIdemAt IsHeckeElt)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.SeriesTie
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.artinMap_splitPlaceUniformiser_eq_frobenius_inv : ∀ (D : D7) (Ω : Type) [Field Ω] [Algebra D.host.E Ω] (A : Type) [CommGroup A] (a : Recip D Ω), a.Good → ∀ φ : G D.host.E Ω →* A, IsOpen (φ.ker : Set (G D.host.E Ω)) → ∀ (P : Pl D.host.E) (e : AE D), IsIdemAt e P → ∀ ϖ : 𝓞 D.host.E, ϖ ∈ P.asIdeal → ϖ ∉ P.asIdeal ^ 2 → ∀ x : (AE D)ˣ, (x : AE D) = e * incA D (ϖ : D.host.E) + (1 - e) → ∀ B : ValuationSubring Ω, IsPlaceOver B P → (∀ τ ∈ Ine (F := D.host.E) B, φ τ = 1) → ∀ σ : G D.host.E Ω, IsFrob (F := D.host.E) B (normV P) σ → a.pull φ x = (φ σ)⁻¹ := by sorry
