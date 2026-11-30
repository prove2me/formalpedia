-- Prove2me | Theorems.hex_fe.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_Br_extendOne_mulVec_single_last
-- name    : Formalism.L2.GlobalTheoryTheory.Br.extendOne_mulVec_single_last
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:21:29.370646+00:00
-- url     : https://prove2.me/theorems/fee4ad8b-83d9-4859-b99b-6918f8208325
-- title:
--   Br: extend One mul Vec single last
-- statement:
--   The Br construction uses the extend One mul Vec single last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ExtendOneMulVecSingleLast.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ExtendOneMulVecSingleLast.lean#L29-L34

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin
import Definitions.hex_a1.hex_7d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExtendOneMulVecSingleLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.Br.extendOne_mulVec_single_last (g : Matrix (Fin n) (Fin n) R) : blk1 g *ᵥ Pi.single (Fin.last n) 1 = Pi.single (Fin.last n) 1 := by sorry
