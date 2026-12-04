-- Prove2me | Theorems.hex_f1.hex_1d.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_TwistChoiceExample_Examples__stdLat_isLattice_7f3c2723bc98
-- name    : P2M_GlobalTheory_IndefiniteRowSideFullHecke_TwistChoiceExample_Examples__stdLat_isLattice_7f3c2723bc98
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:35.858323+00:00
-- url     : https://prove2.me/theorems/f11d6b6e-7445-57e2-ab57-70057136cfdc
-- title:
--   P2 M Global Theory Indefinite Row Side Full Hecke Twist Choice Example Examples  std Lat is Lattice 7f3c2723bc98: P2 M Global Theory Indefinite Row Side Full Hecke Twist Choice Example Examples  std L
-- statement:
--   The P2 M Global Theory Indefinite Row Side Full Hecke Twist Choice Example Examples  std Lat is Lattice 7f3c2723bc98 construction uses the P2 M Global Theory Indefinite Row Side Full Hecke Twist Choice Example Examples  std Lat is Lattice 7f3c2723bc98 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TwistChoiceExample.lean#L119-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TwistChoiceExample.lean#L119-L123

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_e3.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistChoiceExample
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TwistChoiceExample
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {A : DefAmb Bs}
  {fc : DefSub A → DefFace Bs}
open GlobalTheory.IndefiniteRowSideFullHecke.TwistChoiceExample.Examples₂
variable (K) (v0 : InfinitePlace K)
omit [StarRing K]

theorem P2M_GlobalTheory_IndefiniteRowSideFullHecke_TwistChoiceExample_Examples__stdLat_isLattice_7f3c2723bc98 : Submodule.IsLattice K (stdLat K) := by sorry

alias «GlobalTheory».«IndefiniteRowSideFullHecke».«TwistChoiceExample».«Examples₂».«stdLat_isLattice» := P2M_GlobalTheory_IndefiniteRowSideFullHecke_TwistChoiceExample_Examples__stdLat_isLattice_7f3c2723bc98
