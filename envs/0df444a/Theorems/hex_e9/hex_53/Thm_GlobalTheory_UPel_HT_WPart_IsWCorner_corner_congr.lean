-- Prove2me | Theorems.hex_e9.hex_53.Thm_GlobalTheory_UPel_HT_WPart_IsWCorner_corner_congr
-- name    : GlobalTheory.UPel.HT.WPart.IsWCorner.corner_congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:46:18.292212+00:00
-- url     : https://prove2.me/theorems/e953ca59-7e8e-59c8-ad14-8c2220413d99
-- title:
--   Is WCorner: corner congr
-- statement:
--   The Is WCorner construction uses the corner congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsCompletionAt.lean#L42-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsCompletionAt.lean#L42-L51

import Mathlib
import Definitions.hex_c6.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRankOneIdem
import Definitions.hex_bb.hex_51.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_RangeOnLieUnitEOne
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_3f.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCompletionAt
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.WPart
open GlobalTheory.UPel.HT GlobalTheory.VDiv GlobalTheory.VDefo GlobalTheory.MoritaHT GlobalTheory.IwLevel GlobalTheory.DrinLev.HT IsLocalRing
variable {p : ℕ} [Fact p.Prime]
variable {Λ : Type} [Ring Λ] {Ow : Type} [CommRing Ow] {n : ℕ} [NeZero n] {T : Type} [CommRing T]
  [Algebra Ow T]

theorem GlobalTheory.UPel.HT.WPart.IsWCorner.corner_congr {πw : Λ →+* Matrix (Fin n) (Fin n) Ow} {E : Λ} {G : PDivGroup p T}
    {ρ : PDivGroup.Action Λ G} {H : VarpiDivModule p Ow T} {iH : H.G ⟶ G} {rH : G ⟶ H.G}
    (h : IsWCorner πw E ρ H iH rH) {c c' : Λ} (hc : πw c = πw c') :
    iH ≫ (ρ c : G ⟶ G) ≫ rH = iH ≫ (ρ c' : G ⟶ G) ≫ rH := by sorry
