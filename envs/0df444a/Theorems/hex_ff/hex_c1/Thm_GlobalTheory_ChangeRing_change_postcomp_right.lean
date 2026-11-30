-- Prove2me | Theorems.hex_ff.hex_c1.Thm_GlobalTheory_ChangeRing_change_postcomp_right
-- name    : GlobalTheory.ChangeRing.change_postcomp_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:17:36.258624+00:00
-- url     : https://prove2.me/theorems/ffc1172e-5330-45bc-9847-ea47de56ff30
-- title:
--   Change Ring: change postcomp right
-- statement:
--   The Change Ring construction uses the change postcomp right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsGrothendieckAbelianPresheaf.lean#L368-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsGrothendieckAbelianPresheaf.lean#L368-L374

import Mathlib
import Definitions.hex_6e.hex_80.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsGrothendieckAbelianPresheaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite Abelian
open GlobalTheory GlobalTheory.ChangeRing
universe w w' w'' v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
attribute [local instance] Ext.subsingleton_of_injective
attribute [local instance] isGrothendieckAbelian_sheaf
variable {R S : Type 1} [CommRing R] [CommRing S] (f : R →+* S)
variable {F F' : Sheaf J (ModuleCat.{1} R)} {G G' : Sheaf J (ModuleCat.{1} S)}

theorem GlobalTheory.ChangeRing.change_postcomp_right (u : F ⟶ (res J f).obj G) (v : G ⟶ G') (T : Cᵒᵖ ⥤ Type 1) (n : ℕ)
    (x : Ext.{1} ((freeSheaf J R).obj T) F n) :
    (change J f u T n x).comp (Ext.mk₀ v) (add_zero n) = change J f (u ≫ (res J f).map v) T n x := by sorry
