-- Prove2me | Theorems.hex_ec.hex_d0.Thm_P2M_GlobalTheory_Ex_UnitVal_val___02cadc56e304
-- name    : P2M_GlobalTheory_Ex_UnitVal_val___02cadc56e304
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:12:04.01891+00:00
-- url     : https://prove2.me/theorems/ecd097f5-975a-54f8-85e2-cdc0a39a4179
-- title:
--   P2 M Global Theory Ex Unit Val val   02cadc56e304: P2 M Global Theory Ex Unit Val val   02cadc56e304
-- statement:
--   The P2 M Global Theory Ex Unit Val val   02cadc56e304 construction uses the P2 M Global Theory Ex Unit Val val   02cadc56e304 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IntegralGaugeValuesAreValuationUnits.lean#L121-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IntegralGaugeValuesAreValuationUnits.lean#L121-L130

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_de.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IntegralGaugeValuesAreValuationUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.UnitVal
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {C : Type} [Field C] [Algebra (FractionRing R) C]
  {N : NumD C} {ν : NumOf D C N} {S : ValuationSubring C} {s : Sp S ⟶ Sp R}

theorem P2M_GlobalTheory_Ex_UnitVal_val___02cadc56e304 (hν : ν.Integral S) (hs : spMap S.subtype ≫ s = (TF (R := R) C).hom)
    (x y u : N.A) : S.valuation ((N.θ x y u : C)) = 1 := by sorry

alias «GlobalTheory».«Ex».«UnitVal».«val_θ» := P2M_GlobalTheory_Ex_UnitVal_val___02cadc56e304
