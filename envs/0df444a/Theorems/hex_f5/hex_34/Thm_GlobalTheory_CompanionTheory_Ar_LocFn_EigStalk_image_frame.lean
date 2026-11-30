-- Prove2me | Theorems.hex_f5.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_EigStalk_image_frame
-- name    : GlobalTheory.CompanionTheory.Ar.LocFn.EigStalk.image_frame
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:42:24.506106+00:00
-- url     : https://prove2.me/theorems/f53471ff-d0a0-5289-843d-c4320edcf37a
-- title:
--   Eig Stalk: image frame
-- statement:
--   The Eig Stalk construction uses the image frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsStableEigenTangents.lean#L84-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsStableEigenTangents.lean#L84-L117

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelEigenvectorsActionStatement
import Definitions.hex_7b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueCmEmbeddingEigenvectorSumStatement
import Definitions.hex_19.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStableEigenTangents
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn GlobalTheory.CompanionTheory.Ar.LocFn.EigStalk
variable {ι O : Type} [Fintype ι] [CommRing O]
variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]
variable {T N' : Type} [CommRing T] [AddCommGroup N'] [Module T N']

theorem GlobalTheory.CompanionTheory.Ar.LocFn.EigStalk.image_frame [DecidableEq ι] {θ : R →+* T} {ρ : O →+* Module.End R N} {τ : ι → O →+* R}
    {ρ' : O →+* Module.End T N'} (h' : Splits ρ' fun s => θ.comp (τ s)) {r : ι → ℕ}
    (b : ∀ s, Module.Basis (Fin (r s)) R (eigSp ρ (τ s))) (β : N →ₛₗ[θ] N')
    (B : Module.Basis (Σ s, Fin (r s)) T N') (hB : ∀ s i, B ⟨s, i⟩ = β (b s i))
    (hρ : ∀ a e, ρ' a (β e) = β (ρ a e)) (s : ι) :
    LinearIndependent T (fun i => β (b s i)) ∧
      Submodule.span T (Set.range fun i => β (b s i)) = eigSp ρ' (θ.comp (τ s)) := by sorry
