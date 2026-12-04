-- Prove2me | Theorems.hex_db.hex_97.Thm_GlobalTheory_Core_Ht2_CplData_phi_apply
-- name    : GlobalTheory.Core.Ht2.CplData.phi_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:16:23.689769+00:00
-- url     : https://prove2.me/theorems/db97b69e-2ecf-5899-a4ec-de61a7fdd27d
-- title:
--   Cpl Data: phi apply
-- statement:
--   The Cpl Data construction uses the phi apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ColMatchAll.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ColMatchAll.lean#L44-L45

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_2e.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColHeightWith
import Definitions.hex_24.hex_06.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PairLeIffPairHtLe
import Definitions.hex_78.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColMatchAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Ht2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} (I : TC B X) (u : B.Word) (a : I.ι)
variable {I u a}

theorem GlobalTheory.Core.Ht2.CplData.phi_apply (c : CplData I u a) (h : I.Ok) (hX : B.fields.Ok) (x : (RamH I u hX).V) (z : RowsK I a) :
    c.phi h hX x z = c.per h hX x.1 z := by sorry
