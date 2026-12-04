-- Prove2me | Theorems.hex_de.hex_ec.Thm_GlobalTheory_MatchCoord_comp_fromSpec
-- name    : GlobalTheory.MatchCoord.comp_fromSpec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:46:01.605491+00:00
-- url     : https://prove2.me/theorems/deecf68b-fbf6-5ef6-a9a3-1e70ef495f12
-- title:
--   Match Coord: comp from Spec
-- statement:
--   The Match Coord construction uses the comp from Spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/MeetsOpensOfSeparatesSections.lean#L141-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/MeetsOpensOfSeparatesSections.lean#L141-L161

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MatchCoord
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleSpan GlobalTheory.ThetaScalar
variable {F : Type} [Field F] {X X' Y : Scheme.{0}} {J : Type*}
variable {x : J → (Sp F ⟶ X)} {x' : J → (Sp F ⟶ X')}

theorem GlobalTheory.MatchCoord.comp_fromSpec (U : X.Opens) {D : X'.Opens} (hD : IsAffineOpen D) (r : Γ(X', D) →+* Γ(X, U))
    (y : Sp F ⟶ U.toScheme) (q : Sp F ⟶ X') (hy : ⊤ ≤ (y ≫ U.ι) ⁻¹ᵁ U) (hq : ⊤ ≤ q ⁻¹ᵁ D)
    (h : ∀ φ, valF (y ≫ U.ι) U (r φ) = valF q D φ) :
    y ≫ U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom r) ≫ hD.fromSpec = q := by sorry
