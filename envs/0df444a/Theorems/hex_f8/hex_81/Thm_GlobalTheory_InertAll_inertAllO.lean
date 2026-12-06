-- Prove2me | Theorems.hex_f8.hex_81.Thm_GlobalTheory_InertAll_inertAllO
-- name    : GlobalTheory.InertAll.inertAllO
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:00:35.430486+00:00
-- url     : https://prove2.me/theorems/f88118a3-0ad8-5f76-899e-80f2f96e8fca
-- title:
--   Inert All: inert All O
-- statement:
--   The Inert All construction uses the inert All O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilDatumFixesLatticeVacuaAtInertPlaces.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilDatumFixesLatticeVacuaAtInertPlaces.lean#L47-L48

import Mathlib
import Definitions.hex_f1.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilFull
import Definitions.hex_c4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilOperatorLatticeStabiliserFixesVacuumNonsplit
import Definitions.hex_4d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedHomLatticeIffFrameStabiliserAction
import Definitions.hex_4d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsEtaTildeUnramified
import Definitions.hex_f9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDatumFixesLatticeVacuaAtInertPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.InertAll

theorem GlobalTheory.InertAll.inertAllO : ∀ D : D7, Formalism.IndefR.WeilFull.InertAllO D := by sorry
