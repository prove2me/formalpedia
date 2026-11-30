-- Prove2me | Theorems.hex_f1.hex_d5.Thm_CompanionTheory_D_gk_HC_mem_upq_of_adjZD
-- name    : CompanionTheory.D.gk.HC.mem_upq_of_adjZD
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:29:44.002413+00:00
-- url     : https://prove2.me/theorems/f1d55b8a-f12d-567b-94e9-f43ce1f68db2
-- title:
--   HC: mem upq of adj ZD
-- statement:
--   The HC construction uses the mem upq of adj ZD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/LogNormEstimates.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/LogNormEstimates.lean#L39-L44

import Definitions.hex_4b.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_Clause1
import Definitions.hex_4f.hex_fe.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Upqcpt
import Definitions.hex_1e.hex_4e.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_LogNormEstimates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open Formalism.BasicNotions.TH
variable {p q : ℕ}

theorem CompanionTheory.D.gk.HC.mem_upq_of_adjZD {Y : Mat p q} (h : adjZ Y = -Y) : Y ∈ upq p q := by sorry
