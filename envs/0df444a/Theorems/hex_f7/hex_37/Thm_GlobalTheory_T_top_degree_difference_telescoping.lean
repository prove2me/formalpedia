-- Prove2me | Theorems.hex_f7.hex_37.Thm_GlobalTheory_T_top_degree_difference_telescoping
-- name    : GlobalTheory.T.top_degree_difference_telescoping
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:08:23.158448+00:00
-- url     : https://prove2.me/theorems/f737b0c3-ad62-5e95-8310-53c372b64888
-- title:
--   T: top degree difference telescoping
-- statement:
--   The T construction uses the top degree difference telescoping property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopDegreeDifferenceTelescopingStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopDegreeDifferenceTelescopingStatement.lean#L7-L8

import Mathlib
import Definitions.hex_28.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDifferenceTelescoping
import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_61.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDifferenceTelescopingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Mean4O
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.top_degree_difference_telescoping : ∀ {e : ℕ} (M : Man e) (K : Calc M) (v : K.V) (φ φ' : M.Fun), M.Smooth φ → M.Smooth φ' → K.top (v + K.ar φ) - K.top (v + K.ar φ') = ∑ i ∈ Finset.range (e + 1), M.int (fun k : Fin e => K.c1 (if (k : ℕ) < i then v + K.ar φ else v + K.ar φ')) (φ - φ') := by sorry
