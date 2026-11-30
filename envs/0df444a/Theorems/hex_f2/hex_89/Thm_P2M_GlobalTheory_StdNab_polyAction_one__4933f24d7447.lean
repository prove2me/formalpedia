-- Prove2me | Theorems.hex_f2.hex_89.Thm_P2M_GlobalTheory_StdNab_polyAction_one__4933f24d7447
-- name    : P2M_GlobalTheory_StdNab_polyAction_one__4933f24d7447
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:14:45.268154+00:00
-- url     : https://prove2.me/theorems/f2896265-69db-5532-9db0-7ea46d201b74
-- title:
--   P2 M Global Theory Std Nab poly Action one  4933f24d7447: P2 M Global Theory Std Nab poly Action one  4933f24d7447
-- statement:
--   The P2 M Global Theory Std Nab poly Action one  4933f24d7447 construction uses the P2 M Global Theory Std Nab poly Action one  4933f24d7447 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/MemOfForallLocP.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/MemOfForallLocP.lean#L71-L73

import Mathlib
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_53.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActPMemLocPNabStdOfIsBasisAt
import Definitions.hex_41.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapEqOfMemNabStd
import Definitions.hex_46.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MemOfForallLocP
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_b9.hex_d6.Thm_P2M_Formalism_L2_DIV_polyAction_one__f4d3cf3e4198

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.FrameRead
open scoped Classical
open GlobalTheory GlobalTheory.StdNab
open IsDedekindDomain

theorem P2M_GlobalTheory_StdNab_polyAction_one__4933f24d7447 {K Ix : Type} [Field K] [Fintype Ix] {n : ℕ} (lam : Ix → DomWeight n) (F : Pol K Ix n) :
    actP lam 1 F = F := by sorry

alias «GlobalTheory».«StdNab».«polyAction_one₂» := P2M_GlobalTheory_StdNab_polyAction_one__4933f24d7447
