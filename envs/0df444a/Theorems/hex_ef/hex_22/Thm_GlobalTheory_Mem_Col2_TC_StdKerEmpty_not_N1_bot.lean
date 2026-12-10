-- Prove2me | Theorems.hex_ef.hex_22.Thm_GlobalTheory_Mem_Col2_TC_StdKerEmpty_not_N1_bot
-- name    : GlobalTheory.Mem.Col2.TC.StdKerEmpty.not_N1_bot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T12:25:01.133306+00:00
-- url     : https://prove2.me/theorems/ef22d01e-be7f-5d3b-8b29-6bfb08da9ea6
-- title:
--   Std Ker Empty: not N1 bot
-- statement:
--   The Std Ker Empty construction uses the not N1 bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetIdStdBot.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetIdStdBot.lean#L53-L58

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_9d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetIdStdBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (Z : Later B (I.cols l))
open GlobalTheory.Mem.Col2.TC.StdKerEmpty

theorem GlobalTheory.Mem.Col2.TC.StdKerEmpty.not_N1_bot (D : D7) : ¬ TaylorLogMetric.N1 D ⊥ := by sorry
