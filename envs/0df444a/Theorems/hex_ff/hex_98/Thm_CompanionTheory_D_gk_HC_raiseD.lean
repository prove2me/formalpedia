-- Prove2me | Theorems.hex_ff.hex_98.Thm_CompanionTheory_D_gk_HC_raiseD
-- name    : CompanionTheory.D.gk.HC.raiseD
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T16:29:47.696151+00:00
-- url     : https://prove2.me/theorems/ff98197c-d555-572d-97a1-bda80ed45206
-- title:
--   HC: raise D
-- statement:
--   The HC construction uses the raise D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/LogNormEstimates.lean#L129-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/LogNormEstimates.lean#L129-L139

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
variable {p q : ℕ} {M : GKMod p q}

theorem CompanionTheory.D.gk.HC.raiseD {μ : Ix p q → ℚ} {y : M.V} (hy : y ∈ wtSub M.act μ) (a b : Ix p q) :
    M.act (Eab a b) y ∈ wtSub M.act (shD μ a b) := by sorry
