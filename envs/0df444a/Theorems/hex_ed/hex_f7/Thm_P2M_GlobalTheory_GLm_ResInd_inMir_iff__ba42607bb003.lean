-- Prove2me | Theorems.hex_ed.hex_f7.Thm_P2M_GlobalTheory_GLm_ResInd_inMir_iff__ba42607bb003
-- name    : P2M_GlobalTheory_GLm_ResInd_inMir_iff__ba42607bb003
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:12:27.152459+00:00
-- url     : https://prove2.me/theorems/edf7df0a-1e2e-44d5-b58e-7b9c5736b2aa
-- title:
--   P2 M Global Theory GLm Res Ind in Mir iff  ba42607bb003: P2 M Global Theory GLm Res Ind in Mir iff  ba42607bb003
-- statement:
--   The P2 M Global Theory GLm Res Ind in Mir iff  ba42607bb003 construction uses the P2 M Global Theory GLm Res Ind in Mir iff  ba42607bb003 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionBlockDiagEqHarishChandraGelfan.lean#L325-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionBlockDiagEqHarishChandraGelfan.lean#L325-L338

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_74.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionBlockDiagEqHarishChandraGelfan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.ResInd
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem P2M_GlobalTheory_GLm_ResInd_inMir_iff__ba42607bb003 {k : ℕ} (M : Mt g (k + 1)) : InMir M ↔ InPar k M ∧ br k 1 M = 1 := by sorry

alias «GlobalTheory».«GLm».«ResInd».«inMir_iff'» := P2M_GlobalTheory_GLm_ResInd_inMir_iff__ba42607bb003
