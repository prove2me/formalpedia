-- Prove2me | Theorems.hex_f8.hex_7a.Thm_GlobalTheory_PolFan_StrictData_faceCut_data
-- name    : GlobalTheory.PolFan.StrictData.faceCut_data
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:30:22.079258+00:00
-- url     : https://prove2.me/theorems/f87a695d-11f6-5979-bcf3-189773008eec
-- title:
--   Strict Data: face Cut data
-- statement:
--   The Strict Data construction uses the face Cut data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUniformStrictnessAndFaceCutBounds.lean#L233-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUniformStrictnessAndFaceCutBounds.lean#L233-L296

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_ce.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonDenominatorStrictnessSmoothFan
import Definitions.hex_e7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMultCellsAmongOfIsPolyFan
import Definitions.hex_3d.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyFanFaceCutByIntLinearFormIsCell
import Definitions.hex_22.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormFromFinsupp
import Definitions.hex_be.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniformStrictnessAndFaceCutBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.StrictData
variable {O : Type} [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] {bar : O → O} {φ : InvFun O}
  {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]

theorem GlobalTheory.PolFan.StrictData.faceCut_data (hP : IsPolyFanOn bar φ X) [Module.Finite ℤ X] {m m' : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X}
    (hγ : IsCell bar φ γ) {N NF : ℕ} (hN : 0 < N) {ℓ ℓF : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ}
    (hℓ : StrictWith bar φ N ℓ γ) {s : Fin m' ↪ Fin m} {h : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ} (hh : IsFaceCut γ s h)
    (hF : StrictWith bar φ NF ℓF fun j => γ (s j)) :
    IsFaceCut γ s ((N : ℤ) • ℓF - (NF : ℤ) • ℓ) ∧ (∀ β, InRCone γ β → 0 < h β → 0 < ((N : ℤ) • ℓF - (NF : ℤ) • ℓ) β) ∧
      ∀ β ∈ balForms bar X, (∀ y, 0 ≤ β y y) → -(((N : ℤ) • ℓF - (NF : ℤ) • ℓ) β) ≤ (NF : ℤ) * ℓ β := by sorry
