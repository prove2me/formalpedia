-- Prove2me | Theorems.hex_de.hex_05.Thm_GlobalTheory_SpreadTorSection_bc_point
-- name    : GlobalTheory.SpreadTorSection.bc_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:06:11.875576+00:00
-- url     : https://prove2.me/theorems/de05789d-6a0f-551b-b256-2c4a1a1b368c
-- title:
--   Spread Tor Section: bc point
-- statement:
--   The Spread Tor Section construction uses the bc point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusPointSectionAlongSpreadingTrait.lean#L65-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusPointSectionAlongSpreadingTrait.lean#L65-L85

import Mathlib
import Definitions.hex_ac.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndOnId
import Definitions.hex_69.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricTorsionSectionEqPulledTraitPointField
import Definitions.hex_f5.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusPointSectionAlongSpreadingTrait
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Eq8 GlobalTheory.Poinc.Sep.Spz Classical
noncomputable section
open GlobalTheory GlobalTheory.SpreadTorSection

theorem GlobalTheory.SpreadTorSection.bc_point {W L X : Type} [CommRing W] [CommRing L] [AddCommGroup X] (f : W →+* L)
    {GW : Over (Sp W)} [GrpObj GW] {GLf : Over (Sp L)} [GrpObj GLf] {n : GLf.left ⟶ GW.left}
    (hn : IsGrpPullback GLf GW (spMap f) n) (j : splitTorus (Sp W) X ⟶ GW)
    (τW : Multiplicative X →* Wˣ) (τL : Multiplicative X →* Lˣ) (hτ : ∀ χ, (τL χ : L) = f (τW χ : W))
    (zW : Over.mk (spMap (RingHom.id W)) ⟶ splitTorus (Sp W) X)
    (hzW : ∀ χ, GlobalTheory.UU.chV zW χ = unitOn (τW (Multiplicative.ofAdd χ)))
    (zL : Over.mk (spMap (RingHom.id L)) ⟶ splitTorus (Sp L) X)
    (hzL : ∀ χ, GlobalTheory.UU.chV zL χ = unitOn (τL (Multiplicative.ofAdd χ))) :
    spMap f ≫ (zW ≫ j).left = (zL ≫ GlobalTheory.TorusPart.pullTorus hn j).left ≫ n := by sorry
