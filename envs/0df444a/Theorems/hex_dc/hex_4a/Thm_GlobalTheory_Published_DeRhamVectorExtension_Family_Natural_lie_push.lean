-- Prove2me | Theorems.hex_dc.hex_4a.Thm_GlobalTheory_Published_DeRhamVectorExtension_Family_Natural_lie_push
-- name    : GlobalTheory.Published.DeRhamVectorExtension.Family.Natural.lie_push
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:06:26.389197+00:00
-- url     : https://prove2.me/theorems/dc4ab69d-160c-53a8-b637-505ff69368df
-- title:
--   Natural: lie push
-- statement:
--   The Natural construction uses the lie push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/DeRhamVectorExtension.lean#L83-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/DeRhamVectorExtension.lean#L83-L88

import Mathlib
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_1d.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DeRhamVectorExtension_93df79d54dfc125a
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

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
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme)
open GlobalTheory.Cris (dp0)
open GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.DeRhamVectorExtension
variable {p : ℕ} {e : Family p} {R : Type} [CommRing R] (hR : IsNilpotent (p : R))
  {A B : Over (Sp R)} [GrpObj A] [GrpObj B] (hA : IsAbelianScheme A) (hB : IsAbelianScheme B)
  {G H : PDivGroup p R} (t : G.TorsionTower A) (u : H.TorsionTower B)
variable [Fact p.Prime]

theorem GlobalTheory.Published.DeRhamVectorExtension.Family.Natural.lie_push (he : e.Natural) (f : A ⟶ B) [IsMonHom f] (h : HdR A) :
    e.lie hR hB u (push (dp0 R) (𝟙 _) f h) = PDivGroup.lieUnivMap (t.map u f) (e.lie hR hA t h) := by sorry
