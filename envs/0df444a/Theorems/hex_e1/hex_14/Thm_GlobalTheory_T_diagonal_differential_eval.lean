-- Prove2me | Theorems.hex_e1.hex_14.Thm_GlobalTheory_T_diagonal_differential_eval
-- name    : GlobalTheory.T.diagonal_differential_eval
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:35:43.44014+00:00
-- url     : https://prove2.me/theorems/e114649b-0168-41ee-8cd0-9c880234402d
-- title:
--   T: diagonal differential eval
-- statement:
--   The T construction uses the diagonal differential eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalDifferentialEval.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalDifferentialEval.lean#L8-L9

import Mathlib
import Definitions.hex_d1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousClassSubstitution
import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalDifferentialEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
universe u v
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.diagonal_differential_eval : ∀ {C : Type u} [Category.{v} C] [Preadditive C] (Y : SimplicialObject (SimplicialObject C)) (n : ℕ), (ev Y).map (dD (n + 1) n) = (diagCx Y).d (n + 1) n := by sorry
