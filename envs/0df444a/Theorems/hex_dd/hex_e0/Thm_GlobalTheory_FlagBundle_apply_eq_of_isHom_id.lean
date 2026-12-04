-- Prove2me | Theorems.hex_dd.hex_e0.Thm_GlobalTheory_FlagBundle_apply_eq_of_isHom_id
-- name    : GlobalTheory.FlagBundle.apply_eq_of_isHom_id
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:22:28.728601+00:00
-- url     : https://prove2.me/theorems/dde07e0c-7025-5b54-b808-eaed5b2d5d76
-- title:
--   Flag Bundle: apply eq of is Hom id
-- statement:
--   The Flag Bundle construction uses the apply eq of is Hom id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsVarietyFlagRefinementBundleOfGoodModel.lean#L63-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsVarietyFlagRefinementBundleOfGoodModel.lean#L63-L70

import Mathlib
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_dc.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsVarietyFlagRefinementBundleOfGoodModel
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
open GlobalTheory GlobalTheory.FlagBundle
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier
variable {F : Type} [Field F] {Ω Ω' : Type} [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω']

theorem GlobalTheory.FlagBundle.apply_eq_of_isHom_id {M : RatModel F Ω} {χ : Ω →ₐ[F] Ω} (h : M.IsHom M χ (𝟙 M.Z)) (x : Ω) : χ x = x := by sorry
