-- Prove2me | Theorems.hex_dc.hex_4a.Thm_P2M_GlobalTheory_TorsionForm_OneVec_CurvPull_wedge_smul__28c4aa4cdd92
-- name    : P2M_GlobalTheory_TorsionForm_OneVec_CurvPull_wedge_smul__28c4aa4cdd92
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:24:20.325227+00:00
-- url     : https://prove2.me/theorems/dc4aa6c6-e8ff-5554-aef8-5953b17d0131
-- title:
--   P2 M Global Theory Torsion Form One Vec Curv Pull wedge smul  28c4aa4cdd92: P2 M Global Theory Torsion Form One Vec Curv Pull wedge smul  28c4aa4cdd92
-- statement:
--   The P2 M Global Theory Torsion Form One Vec Curv Pull wedge smul  28c4aa4cdd92 construction uses the P2 M Global Theory Torsion Form One Vec Curv Pull wedge smul  28c4aa4cdd92 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvaturePullbackOneVector.lean#L113-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvaturePullbackOneVector.lean#L113-L114

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec GlobalTheory.TorsionForm.OneVec.CurvPull
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem P2M_GlobalTheory_TorsionForm_OneVec_CurvPull_wedge_smul__28c4aa4cdd92 {m : ℕ} (i : Fin m) (c : ℂ) (w : Ext m) : wedge i (c • w) = c • wedge i w := by sorry

alias «GlobalTheory».«TorsionForm».«OneVec».«CurvPull».«wedge_smul'» := P2M_GlobalTheory_TorsionForm_OneVec_CurvPull_wedge_smul__28c4aa4cdd92
