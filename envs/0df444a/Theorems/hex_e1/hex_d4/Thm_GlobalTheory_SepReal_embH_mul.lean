-- Prove2me | Theorems.hex_e1.hex_d4.Thm_GlobalTheory_SepReal_embH_mul
-- name    : GlobalTheory.SepReal.embH_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:31:02.312281+00:00
-- url     : https://prove2.me/theorems/e1d44e2c-6980-4b3f-b279-ea9710592de3
-- title:
--   Sep Real: emb H mul
-- statement:
--   The Sep Real construction uses the emb H mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ProjExists.lean#L126-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ProjExists.lean#L126-L131

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_f6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LinMulti
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SepReal
variable {n : ℕ}

theorem GlobalTheory.SepReal.embH_mul (e : Option (Fin n) ≃ Fin (n + 1)) (h h' : Mat n) : embH e (h * h') = embH e h * embH e h' := by sorry
