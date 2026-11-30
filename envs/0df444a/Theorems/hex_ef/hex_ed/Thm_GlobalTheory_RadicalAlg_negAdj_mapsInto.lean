-- Prove2me | Theorems.hex_ef.hex_ed.Thm_GlobalTheory_RadicalAlg_negAdj_mapsInto
-- name    : GlobalTheory.RadicalAlg.negAdj_mapsInto
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:35:39.825374+00:00
-- url     : https://prove2.me/theorems/efed95dc-7d6e-4842-a71c-e70dacceaca3
-- title:
--   Radical Alg: neg Adj maps Into
-- statement:
--   The Radical Alg construction uses the neg Adj maps Into property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi.lean#L276-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi.lean#L276-L283

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi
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
open GlobalTheory GlobalTheory.RadicalAlg
open Formalism.REAL
variable {n : ℕ} (ε : Fin n → Bool)

theorem GlobalTheory.RadicalAlg.negAdj_mapsInto {U T : Submodule ℂ (Fin n → ℂ)} {X : Matrix (Fin n) (Fin n) ℂ}
    (h : Matrix.toLin' X ∈ mapsInto U T) :
    Matrix.toLin' (negAdj ε X) ∈ mapsInto (perp ε T) (perp ε U) := by sorry
