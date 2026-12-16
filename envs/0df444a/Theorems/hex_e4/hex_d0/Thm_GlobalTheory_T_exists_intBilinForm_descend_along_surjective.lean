-- Prove2me | Theorems.hex_e4.hex_d0.Thm_GlobalTheory_T_exists_intBilinForm_descend_along_surjective
-- name    : GlobalTheory.T.exists_intBilinForm_descend_along_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:53:43.034949+00:00
-- url     : https://prove2.me/theorems/e4d0024e-282c-5bb3-9808-6cb145f04690
-- title:
--   T: exists int Bilin Form descend along surjective
-- statement:
--   The T construction uses the exists int Bilin Form descend along surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntBilinFormDescendAlongSurjectiveStatement.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntBilinFormDescendAlongSurjectiveStatement.lean#L6-L9

import Mathlib
import Definitions.hex_35.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntBilinFormDescendAlongSurjective
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_21.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntBilinFormDescendAlongSurjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_intBilinForm_descend_along_surjective : ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y), Function.Surjective f → ∀ β : LinearMap.BilinForm ℤ X,
  (∀ x, f x = 0 → ∀ y, β x y = 0) → (∀ x, f x = 0 → ∀ y, β y x = 0) →
  ∃ ζ : LinearMap.BilinForm ℤ Y, ∀ x y, ζ (f x) (f y) = β x y := by sorry
