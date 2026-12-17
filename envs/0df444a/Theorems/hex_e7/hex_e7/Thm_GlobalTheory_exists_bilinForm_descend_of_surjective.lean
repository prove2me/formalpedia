-- Prove2me | Theorems.hex_e7.hex_e7.Thm_GlobalTheory_exists_bilinForm_descend_of_surjective
-- name    : GlobalTheory.exists_bilinForm_descend_of_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:41:15.941104+00:00
-- url     : https://prove2.me/theorems/e7e7137d-e122-58f8-8dbc-74d6a3792562
-- title:
--   Global Theory: exists bilin Form descend of surjective
-- statement:
--   The Global Theory construction uses the exists bilin Form descend of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntBilinFormDescendAlongSurjective.lean#L6-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntBilinFormDescendAlongSurjective.lean#L6-L36

import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_35.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntBilinFormDescendAlongSurjective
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

theorem GlobalTheory.exists_bilinForm_descend_of_surjective {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (hf : Function.Surjective f) (β : LinearMap.BilinForm ℤ X)
    (h1 : ∀ x, f x = 0 → ∀ y, β x y = 0) (h2 : ∀ x, f x = 0 → ∀ y, β y x = 0) :
    ∃ ζ : LinearMap.BilinForm ℤ Y, ∀ x y, ζ (f x) (f y) = β x y := by sorry
