-- Prove2me | Theorems.hex_f8.hex_e8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TransvectionAction_IsTransv_unique
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.IsTransv.unique
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:28:00.005153+00:00
-- url     : https://prove2.me/theorems/f8e88c5d-7c28-5047-990f-151502625fcd
-- title:
--   Is Transv: unique
-- statement:
--   The Is Transv construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/TransvectionAction.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/TransvectionAction.lean#L56-L59

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.IsTransv.unique {S : HSp D} {w v : VA S} {g h : GA D S} (hg : IsTransv S w v g) (hh : IsTransv S w v h) :
    g = h := by sorry
