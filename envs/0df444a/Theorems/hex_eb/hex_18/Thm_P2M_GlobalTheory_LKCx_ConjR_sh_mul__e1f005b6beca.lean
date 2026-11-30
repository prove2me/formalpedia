-- Prove2me | Theorems.hex_eb.hex_18.Thm_P2M_GlobalTheory_LKCx_ConjR_sh_mul__e1f005b6beca
-- name    : P2M_GlobalTheory_LKCx_ConjR_sh_mul__e1f005b6beca
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:14:11.970259+00:00
-- url     : https://prove2.me/theorems/eb182fe5-3517-5fb1-b2a3-91b03aee6739
-- title:
--   P2 M Global Theory LKCx Conj R sh mul  e1f005b6beca: P2 M Global Theory LKCx Conj R sh mul  e1f005b6beca
-- statement:
--   The P2 M Global Theory LKCx Conj R sh mul  e1f005b6beca construction uses the P2 M Global Theory LKCx Conj R sh mul  e1f005b6beca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjOfRelSimilitudePairsSameForm.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjOfRelSimilitudePairsSameForm.lean#L12-L13

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_21.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjOfRelSimilitudePairsSameForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKCx GlobalTheory.LKCx.ConjR
variable {p : ℕ} [Fact p.Prime]

theorem P2M_GlobalTheory_LKCx_ConjR_sh_mul__e1f005b6beca (G : HTGroup p) (a b : G.C) : sh G (a * b) = sh G b * sh G a := by sorry

alias «GlobalTheory».«LKCx».«ConjR».«sh_mul'» := P2M_GlobalTheory_LKCx_ConjR_sh_mul__e1f005b6beca
