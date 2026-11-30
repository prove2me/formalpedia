-- Prove2me | Theorems.hex_e5.hex_8b.Thm_GlobalTheory_Dec_exists_isHaarSub_NW
-- name    : GlobalTheory.Dec.exists_isHaarSub_NW
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:28:18.676049+00:00
-- url     : https://prove2.me/theorems/e58b2486-4ab4-5e57-8e6f-41c1cf68ae1d
-- title:
--   Dec: exists is Haar Sub NW
-- statement:
--   The Dec construction uses the exists is Haar Sub NW property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/HermitianFormUnitaryOneOne.lean#L274-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/HermitianFormUnitaryOneOne.lean#L274-L282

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

theorem GlobalTheory.Dec.exists_isHaarSub_NW {n : ℕ} (ε : Fin n → Bool) (W : Submodule ℂ (Fin n → ℂ)) :
    ∃ ν : Measure (UJ ε), IsHaarSub (NW ε W) ν := by sorry
