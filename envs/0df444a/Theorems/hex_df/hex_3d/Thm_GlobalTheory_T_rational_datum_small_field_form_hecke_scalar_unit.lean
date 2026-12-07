-- Prove2me | Theorems.hex_df.hex_3d.Thm_GlobalTheory_T_rational_datum_small_field_form_hecke_scalar_unit
-- name    : GlobalTheory.T.rational_datum_small_field_form_hecke_scalar_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:47:13.469742+00:00
-- url     : https://prove2.me/theorems/df3dd1a6-523d-5c8f-89cb-f7882154f9c4
-- title:
--   T: rational datum small field form hecke scalar unit
-- statement:
--   The T construction uses the rational datum small field form hecke scalar unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RationalDatumSmallFieldFormHeckeScalarUnitStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RationalDatumSmallFieldFormHeckeScalarUnitStatement.lean#L9-L10

import Mathlib
import Definitions.hex_f0.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalDatumSmallFieldFormHeckeScalarUnit
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_a9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalDatumSmallFieldFormHeckeScalarUnitStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rational_datum_small_field_form_hecke_scalar_unit : ∀ (D : D7) (X : RealSide D) (E : IntegralHeckeForms.XD D) (Y : SerSide X E), (∀ j, 1 ≤ j → j ≤ D.R.m → (Y.S.A j).IsKsForm) ∧ ∀ i b P, P ∉ D.ntw.S0 i → ∃ u : (D.ntw.O i)ˣ, Y.H.cHk i b 1 P = algebraMap (D.ntw.O i) (FractionRing (D.ntw.O i)) u := by sorry
