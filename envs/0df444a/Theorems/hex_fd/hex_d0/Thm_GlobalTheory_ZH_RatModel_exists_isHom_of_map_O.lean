-- Prove2me | Theorems.hex_fd.hex_d0.Thm_GlobalTheory_ZH_RatModel_exists_isHom_of_map_O
-- name    : GlobalTheory.ZH.RatModel.exists_isHom_of_map_O
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T22:53:44.029413+00:00
-- url     : https://prove2.me/theorems/fdd08a68-4902-5af3-926d-94dd6d00d92c
-- title:
--   Rat Model: exists is Hom of map O
-- statement:
--   The Rat Model construction uses the exists is Hom of map O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FunctionFieldIntegralModelExistsIsHomOfMapLocalR.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FunctionFieldIntegralModelExistsIsHomOfMapLocalR.lean#L61-L68

import Mathlib
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoBear
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FunctionFieldIntegralModelExistsIsHomOfMapLocalR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G GlobalTheory.Points
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable {Ω' : Type} [Field Ω'] [Algebra o Ω']

theorem GlobalTheory.ZH.RatModel.exists_isHom_of_map_O :
    ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω) (Ω' : Type) [Field Ω'] [Algebra o Ω']
      (M' : RatModel o Ω') (φ : Ω →ₐ[o] Ω'), (∀ z' : M'.Z, ∃ z : M.Z, ∀ a ∈ M.O z, φ a ∈ M'.O z') →
        ∃ f : M'.Z ⟶ M.Z, M.IsHom M' φ f := by sorry
