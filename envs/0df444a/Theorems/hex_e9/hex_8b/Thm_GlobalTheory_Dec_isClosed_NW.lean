-- Prove2me | Theorems.hex_e9.hex_8b.Thm_GlobalTheory_Dec_isClosed_NW
-- name    : GlobalTheory.Dec.isClosed_NW
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:04:31.423293+00:00
-- url     : https://prove2.me/theorems/e98b55c6-e25d-40d0-bd82-e2c93686287d
-- title:
--   Dec: is Closed NW
-- statement:
--   The Dec construction uses the is Closed NW property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/HermitianFormUnitaryOneOne.lean#L257-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/HermitianFormUnitaryOneOne.lean#L257-L272

import Mathlib
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Dec

theorem GlobalTheory.Dec.isClosed_NW {n : ℕ} (ε : Fin n → Bool) (W : Submodule ℂ (Fin n → ℂ)) : IsClosed (NW ε W) := by sorry
