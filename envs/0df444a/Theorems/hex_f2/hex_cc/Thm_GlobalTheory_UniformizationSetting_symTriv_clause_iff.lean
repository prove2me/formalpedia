-- Prove2me | Theorems.hex_f2.hex_cc.Thm_GlobalTheory_UniformizationSetting_symTriv_clause_iff
-- name    : GlobalTheory.UniformizationSetting.symTriv_clause_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:08:31.480491+00:00
-- url     : https://prove2.me/theorems/f2cce0c6-e63f-5802-9eb3-612b877f2bcc
-- title:
--   Uniformization Setting: sym Triv clause iff
-- statement:
--   The Uniformization Setting construction uses the sym Triv clause iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsUniqueLevelIso.lean#L87-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsUniqueLevelIso.lean#L87-L91

import Mathlib
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSemiAbelianOfLevel
import Definitions.hex_e2.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueLevelIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UU
open GlobalTheory.IndefiniteRowSideFullHecke.AlgebraLevelSetting (SymTriv Level Step FormalTorus Lv pr torus_w)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UniformizationSetting
variable {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] {G : Over (Spec (CommRingCat.of V))} [GrpObj G]
  [IsCommMonObj G] {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
local notation "𝔪" => IsLocalRing.maximalIdeal V

theorem GlobalTheory.UniformizationSetting.symTriv_clause_iff (hG : IsSemiAbelian G) {P : CP G} {P₀ : CP (thickObj V 𝔪 0 G)} (h₀ : IsLevelCP 𝔪 0 P₀ P)
    (Q₀ : TQ (thickObj V 𝔪 0 G) X) :
    (∀ F : FormalTorus 𝔪 Q₀.i, F.HasSymTriv P) ↔ ∃ σ : CubTriv P₀.c Q₀.i, σ.Even := by sorry
