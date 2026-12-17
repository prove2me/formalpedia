-- Prove2me | Theorems.hex_fd.hex_6a.Thm_GlobalTheory_orbMark_coord_lt_one
-- name    : GlobalTheory.orbMark_coord_lt_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:44:30.981988+00:00
-- url     : https://prove2.me/theorems/fd6a3a9b-bd4a-588a-ad39-e9e273d25eb4
-- title:
--   Global Theory: orb Mark coord lt one
-- statement:
--   The Global Theory construction uses the orb Mark coord lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MarkedFormCoordinateLtOneInPrimitiveCell.lean#L10-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MarkedFormCoordinateLtOneInPrimitiveCell.lean#L10-L29

import Mathlib
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_48.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMarkedFormPiecesRaysOfSimplicialCellsStatement
import Definitions.hex_6d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPrimitiveBalancedFormPrimitiveAmongIntFormsStatement
import Definitions.hex_40.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimitiveIntBilinFormEqOfPositiveRealRayStatement
import Definitions.hex_84.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkedFormCoordinateLtOneInPrimitiveCell
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
open GlobalTheory

theorem GlobalTheory.orbMark_coord_lt_one : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (φ : InvFun (𝓞 E)), IsTwInv H φ →
  ∀ {X₀ : Type} [AddCommGroup X₀] [Module (𝓞 E) X₀] [Module.Finite (𝓞 E) X₀] {m₀ : ℕ} (δ₀ : Fin m₀ → LinearMap.BilinForm ℤ X₀) (h₀ : IsCell H.bar φ δ₀),
  LinearIndependent ℤ δ₀ → (∀ i, IsPrim H.bar (⟨δ₀ i, h₀.mem i⟩ : balForms H.bar X₀)) →
  ∀ (v : LinearMap.BilinForm ℤ X₀) (t : Fin m₀ → ℝ), v ≠ 0 → (∀ i, 0 ≤ t i ∧ t i < 1) → toReal v = ∑ i, t i • toReal (δ₀ i) →
  ∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] (m : ℕ) (δ : Fin m → LinearMap.BilinForm ℤ X) (h : IsCell H.bar φ δ),
    LinearIndependent ℤ δ → (∀ i, IsPrim H.bar (⟨δ i, h.mem i⟩ : balForms H.bar X)) →
    ∀ β ∈ balForms H.bar X, (∀ y, 0 ≤ β y y) → (OrbMark.orbFun (𝓞 E) H.w0 v).evalZ β = 1 →
    ∀ c : Fin m → ℝ, (∀ i, 0 ≤ c i) → toReal β = ∑ i, c i • toReal (δ i) → ∀ i, c i < 1 := by sorry
