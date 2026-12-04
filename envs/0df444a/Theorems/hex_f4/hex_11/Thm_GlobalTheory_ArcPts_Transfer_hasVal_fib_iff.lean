-- Prove2me | Theorems.hex_f4.hex_11.Thm_GlobalTheory_ArcPts_Transfer_hasVal_fib_iff
-- name    : GlobalTheory.ArcPts.Transfer.hasVal_fib_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:56:31.882149+00:00
-- url     : https://prove2.me/theorems/f411524d-a308-5ffe-bd98-e8598b381b50
-- title:
--   Transfer: has Val fib iff
-- statement:
--   The Transfer construction uses the has Val fib iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsSecThroughUp.lean#L227-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsSecThroughUp.lean#L227-L235

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_98.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSecThroughUp
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPts GlobalTheory.ArcPts.Transfer
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts GlobalTheory.ConstFam GlobalTheory.FormalValue
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open MonObj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S S' : Scheme.{0}}
  {t : SAB H S} {t' : SAB H S'} {f : S' ⟶ S} (m : SABMap t' t f) {R : Type} [CommRing R] (y' : Sp R ⟶ S')
variable [IsLocalRing R] {w : LB.Iso t'.PP.L (t.PP.L.pull m.φ)}

theorem GlobalTheory.ArcPts.Transfer.hasVal_fib_iff {n : ℕ} {a : SecP t'.PP.L (pullback.fst t'.G.hom y') n}
    {s : SecP t.PP.L (pullback.fst t.G.hom (y' ≫ f)) n}
    (hs : SecThrough w (fun _ : Fin 1 => pullback.fst t'.G.hom y') (fun _ => pullback.fst t.G.hom (y' ≫ f))
      (fun _ => (n : ℤ)) a s (fibIso m y').hom)
    {x' : Over.mk y' ⟶ t'.G} {x : Over.mk (y' ≫ f) ⟶ t.G} (hx : x'.left ≫ m.φ = x.left)
    {τ : t.PP.L.ι → R} {τ' : t'.PP.L.ι → R} (hτ : FrmRel w x'.left τ τ') (r : R) :
    HasVal a (fib x') τ' r ↔ HasVal s (fib x) τ r := by sorry
