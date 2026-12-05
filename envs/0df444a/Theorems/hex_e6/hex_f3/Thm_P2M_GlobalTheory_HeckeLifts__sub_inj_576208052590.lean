-- Prove2me | Theorems.hex_e6.hex_f3.Thm_P2M_GlobalTheory_HeckeLifts__sub_inj_576208052590
-- name    : P2M_GlobalTheory_HeckeLifts__sub_inj_576208052590
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:47:10.115843+00:00
-- url     : https://prove2.me/theorems/e6f3d05c-1e68-5d9e-9342-9e04c010be82
-- title:
--   P2 M Global Theory Hecke Lifts  sub inj 576208052590: P2 M Global Theory Hecke Lifts  sub inj 576208052590
-- statement:
--   The P2 M Global Theory Hecke Lifts  sub inj 576208052590 construction uses the P2 M Global Theory Hecke Lifts  sub inj 576208052590 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeThetaLiftTwistedModelIffUntwisted.lean#L176-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeThetaLiftTwistedModelIffUntwisted.lean#L176-L178

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeOpsIffHeckeLiftsAt
import Definitions.hex_1e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeThetaLiftTwistedModelIffUntwisted
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open Formalism.L2.Col
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.HeckeLifts₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open HeckeLiftsCompare
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat3 D A3 Ks} {F : Face3 D A3}

theorem P2M_GlobalTheory_HeckeLifts__sub_inj_576208052590 (s : Bool) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {A B : Submodule ℂ E}
    (h : Tw.sub s A = Tw.sub s B) : A = B := by sorry

alias «GlobalTheory».«HeckeLifts₂».«sub_inj» := P2M_GlobalTheory_HeckeLifts__sub_inj_576208052590
