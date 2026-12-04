-- Prove2me | Theorems.hex_e7.hex_c3.Thm_GlobalTheory_SeriesTie_CellTie_thU_of_rat
-- name    : GlobalTheory.SeriesTie.CellTie.thU_of_rat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:51:42.453677+00:00
-- url     : https://prove2.me/theorems/e7c3a351-1e69-5222-a87f-4767b5319633
-- title:
--   Cell Tie: th U of rat
-- statement:
--   The Cell Tie construction uses the th U of rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/GoodSetupCountEqZeroOffBadPlaces.lean#L359-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/GoodSetupCountEqZeroOffBadPlaces.lean#L359-L363

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_29.hex_12.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsSplitOfMemAdmissibleConjugatePairPlaces
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GoodSetupCountEqZeroOffBadPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF Vc Wc)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab toAb IsGlobalArtin)
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx)
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.SeriesTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
attribute [instance] Setup.finCl
variable {ρ : Setup X} (hρ : ρ.Good) (Y : NExp D.R D.host D.what₂ D.LL0 N X) {i : X.Tw} {j : Fin D.R.m} {b : Bool}
  (rd : Rd ρ Y i j b)
variable {Y}
open GlobalTheory.SeriesTie.CellTie
variable {hρ rd} (T : CellTie hρ Y rd)
include T

theorem GlobalTheory.SeriesTie.CellTie.thU_of_rat (hR : RatUniv rd) {Q : Finset (Pl D.host.E)} (M : ℕ) (hQ : InRange X i Q) {d : Y.Dat i ((j : ℕ) + 1) b}
    (hd : Disjoint Q (Y.lev i _ b d)) : ∃ x, (∀ a, rd (x a) = ρ.xi i j b Y Q M (T.cls d) (T.coef d) a) ∧
      Y.thU i _ b Q M d = grpSum Y (ρ.ch i) Q M x := by sorry
