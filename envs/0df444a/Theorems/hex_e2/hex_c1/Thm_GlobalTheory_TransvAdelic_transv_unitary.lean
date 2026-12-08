-- Prove2me | Theorems.hex_e2.hex_c1.Thm_GlobalTheory_TransvAdelic_transv_unitary
-- name    : GlobalTheory.TransvAdelic.transv_unitary
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:14:34.149258+00:00
-- url     : https://prove2.me/theorems/e2c1cc9c-481d-55af-9093-81e037d472f9
-- title:
--   Transv Adelic: transv unitary
-- statement:
--   The Transv Adelic construction uses the transv unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TransvectionIsUnitaryAdelic.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TransvectionIsUnitaryAdelic.lean#L15-L16

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryTransvectionUnitaryAndConjugation
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_75.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransvectionIsUnitaryAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.TransvAdelic

theorem GlobalTheory.TransvAdelic.transv_unitary : ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.TransvUnitary D := by sorry
