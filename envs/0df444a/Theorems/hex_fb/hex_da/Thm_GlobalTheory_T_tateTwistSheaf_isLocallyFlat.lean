-- Prove2me | Theorems.hex_fb.hex_da.Thm_GlobalTheory_T_tateTwistSheaf_isLocallyFlat
-- name    : GlobalTheory.T.tateTwistSheaf_isLocallyFlat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:39:44.256812+00:00
-- url     : https://prove2.me/theorems/fbda10bd-da20-5d2b-a714-affdcd583533
-- title:
--   T: tate Twist Sheaf is Locally Flat
-- statement:
--   The T construction uses the tate Twist Sheaf is Locally Flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistSheafIsLocallyFlatStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistSheafIsLocallyFlatStatement.lean#L7-L8

import Mathlib
import Definitions.hex_29.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSheafIsLocallyFlat
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_74.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSheafIsLocallyFlatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tateTwistSheaf_isLocallyFlat : ∀ (q : ℕ) [NeZero q] (i : ℤ), FlatS (tw q i) := by sorry
