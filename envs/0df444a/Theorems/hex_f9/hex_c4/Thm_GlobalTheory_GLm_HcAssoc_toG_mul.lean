-- Prove2me | Theorems.hex_f9.hex_c4.Thm_GlobalTheory_GLm_HcAssoc_toG_mul
-- name    : GlobalTheory.GLm.HcAssoc.toG_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:27:18.045706+00:00
-- url     : https://prove2.me/theorems/f9c45358-92b6-5c03-abba-c010b1188e1e
-- title:
--   Hc Assoc: to G mul
-- statement:
--   The Hc Assoc construction uses the to G mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BlockParabolicProductExtendedByZeroAssoc.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BlockParabolicProductExtendedByZeroAssoc.lean#L24-L26

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_7f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicProductExtendedByZeroAssoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.HcAssoc
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.HcAssoc.toG_mul {n : ℕ} {M N : Mt g n} (h : IsUnit M) (h' : IsUnit N) : toG (M * N) = toG M * toG N := by sorry
