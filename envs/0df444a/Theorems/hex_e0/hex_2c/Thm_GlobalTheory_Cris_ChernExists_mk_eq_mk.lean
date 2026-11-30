-- Prove2me | Theorems.hex_e0.hex_2c.Thm_GlobalTheory_Cris_ChernExists_mk_eq_mk
-- name    : GlobalTheory.Cris.ChernExists.mk_eq_mk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:38:41.539308+00:00
-- url     : https://prove2.me/theorems/e02cfd39-2d97-5c6c-979d-6f903f4c877c
-- title:
--   Chern Exists: mk eq mk
-- statement:
--   The Chern Exists construction uses the mk eq mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsChernExistsUniqueAndIso.lean#L78-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsChernExistsUniqueAndIso.lean#L78-L124

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_36.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineH2SmallCoverBijectiveStatement
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_22.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsChernExistsUniqueAndIso
import Theorems.hex_01.hex_bc.Thm_GlobalTheory_CatCoh_H1_mk_eq_mk
import Theorems.hex_0a.hex_c2.Thm_GlobalTheory_CatCoh_H2_mk_eq_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.ChernExists
variable {R : Type} [CommRing R] {I : Ideal R} {γ : DividedPowers I} {X : Scheme.{0}} {s : X ⟶ Sp R}
universe v u
variable {C : Type u} [Category.{v} C] (G : C ⥤ Thick γ s)

theorem GlobalTheory.Cris.ChernExists.mk_eq_mk (u u' : ∀ T T' : C, (T ⟶ T') → (G.obj T').B) (ℓ ℓ' : Z2 (G ⋙ O γ s))
    (w : ∀ T : C, (G.obj T).B₀) (hw : ∀ T, IsUnit (w T))
    (hu : ∀ T T' φ, IsUnit ((G.obj T').π (u T T' φ)))
    (e : ∀ T T' φ, (G.obj T').π (u' T T' φ) * (G.map φ).φ₀ (w T) = w T' * (G.obj T').π (u T T' φ))
    (h : ∀ T T' T'' φ ψ, (ℓ.1 T T' T'' φ ψ : (G.obj T'').B) ∈ (G.obj T'').J ∧
        dpExp (G.obj T'').δ (ℓ.1 T T' T'' φ ψ) * u T T'' (φ ≫ ψ) =
          (G.map ψ).φ (u T T' φ) * u T' T'' ψ)
    (h' : ∀ T T' T'' φ ψ, (ℓ'.1 T T' T'' φ ψ : (G.obj T'').B) ∈ (G.obj T'').J ∧
        dpExp (G.obj T'').δ (ℓ'.1 T T' T'' φ ψ) * u' T T'' (φ ≫ ψ) =
          (G.map ψ).φ (u' T T' φ) * u' T' T'' ψ) :
    CatCoh.H2.mk _ ℓ' = CatCoh.H2.mk _ ℓ := by sorry
