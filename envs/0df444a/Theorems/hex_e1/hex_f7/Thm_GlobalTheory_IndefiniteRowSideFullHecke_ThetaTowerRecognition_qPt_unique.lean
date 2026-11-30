-- Prove2me | Theorems.hex_e1.hex_f7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ThetaTowerRecognition_qPt_unique
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition.qPt_unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:45:39.891035+00:00
-- url     : https://prove2.me/theorems/e1f73c7f-f4a2-52c7-ab98-a7c28be7956e
-- title:
--   Theta Tower Recognition: q Pt unique
-- statement:
--   The Theta Tower Recognition construction uses the q Pt unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/ThetaTowerRecognition.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/ThetaTowerRecognition.lean#L22-L24

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Ex
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {C : Type} [NormedField C] [Algebra (FractionRing R) C]
  {N : NumD C}

theorem GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition.qPt_unique (ν : NumOf D C N) {k : ℕ} {p : QkPt D C k} {q q' : N.QT k} (h : ν.QPt p q) (h' : ν.QPt p q') :
    q = q' := by sorry
