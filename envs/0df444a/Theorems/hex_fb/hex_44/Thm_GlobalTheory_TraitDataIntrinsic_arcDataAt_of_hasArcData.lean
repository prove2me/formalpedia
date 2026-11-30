-- Prove2me | Theorems.hex_fb.hex_44.Thm_GlobalTheory_TraitDataIntrinsic_arcDataAt_of_hasArcData
-- name    : GlobalTheory.TraitDataIntrinsic.arcDataAt_of_hasArcData
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:05:54.198656+00:00
-- url     : https://prove2.me/theorems/fb44bd20-8f8d-5128-b80c-a26f6e08114b
-- title:
--   Trait Data Intrinsic: arc Data At of has Arc Data
-- statement:
--   The Trait Data Intrinsic construction uses the arc Data At of has Arc Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/DataAtTraitsOfTraitData.lean#L46-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/DataAtTraitsOfTraitData.lean#L46-L84

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_73.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_LocalFramePowerSections
import Definitions.hex_4f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValuationExtension
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_96.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DataAtTraitsOfTraitData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TraitDataIntrinsic
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β)

theorem GlobalTheory.TraitDataIntrinsic.arcDataAt_of_hasArcData {O' : Type} [CommRing O'] [IsDomain O'] {b : O →+* O'} (a : ArcIn D l β O' b) {W : Type}
    [CommRing W] [IsDomain W] [IsLocalRing W] (f : O' →+* W) (u : W) {χ : Sp W ⟶ Y.X} {v : Sp (FractionRing W) ⟶ Xo.XF c}
    (hv : v ≫ Y.j = Out.jK W ≫ χ) (h : Y.HasArcData a (IsLocalRing.maximalIdeal W) f u χ) :
    GlobalTheory.IndefiniteRowSideFullHecke.LocalFramePowerSections.ArcDataAt Xo a f u (v ≫ pullback.fst _ _) := by sorry
