-- Prove2me | Theorems.hex_ef.hex_09.Thm_GlobalTheory_RowsOrb_Basic_mem_orth_iff
-- name    : GlobalTheory.RowsOrb.Basic.mem_orth_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:43:53.792659+00:00
-- url     : https://prove2.me/theorems/ef097bf0-9435-5ead-a357-35bf95a389c0
-- title:
--   Basic: mem orth iff
-- statement:
--   The Basic construction uses the mem orth iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrbitLatticeUnimodularAndPrimitive.lean#L159-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrbitLatticeUnimodularAndPrimitive.lean#L159-L161

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsBisBis
import Definitions.hex_3e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitLatticeUnimodularAndPrimitive
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowsOrb GlobalTheory.RowsOrb.Basic
variable {D : D7} (X : HidaSetting D)

theorem GlobalTheory.RowsOrb.Basic.mem_orth_iff (U : Submodule D.host.E (VS D).V) (v : (VS D).V) :
    v ∈ orth (VS D) U ↔ ∀ x ∈ U, (VS D).hT x v = 0 := by sorry
