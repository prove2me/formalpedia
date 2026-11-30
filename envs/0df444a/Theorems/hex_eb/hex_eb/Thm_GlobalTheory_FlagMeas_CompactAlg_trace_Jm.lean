-- Prove2me | Theorems.hex_eb.hex_eb.Thm_GlobalTheory_FlagMeas_CompactAlg_trace_Jm
-- name    : GlobalTheory.FlagMeas.CompactAlg.trace_Jm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:33:10.959282+00:00
-- url     : https://prove2.me/theorems/ebebaf7c-51b4-4534-8395-9069ab1d0776
-- title:
--   Compact Alg: trace Jm
-- statement:
--   The Compact Alg construction uses the trace Jm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebrasMaxCompactAndLeviInter.lean#L184-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebrasMaxCompactAndLeviInter.lean#L184-L193

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_dd.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebrasMaxCompactAndLeviInter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.CompactAlg
variable {n : ℕ}

theorem GlobalTheory.FlagMeas.CompactAlg.trace_Jm (ε : Fin n → Bool) (p q : ℕ) (hp : (univ.filter fun a => ε a = true).card = p)
    (hq : (univ.filter fun a => ε a = false).card = q) :
    (Formalism.REAL.Jm ε).trace = (p : ℂ) - q ∧ (n : ℂ) = p + q := by sorry
