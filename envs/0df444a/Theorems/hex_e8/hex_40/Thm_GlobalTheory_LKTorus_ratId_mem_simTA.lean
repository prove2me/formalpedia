-- Prove2me | Theorems.hex_e8.hex_40.Thm_GlobalTheory_LKTorus_ratId_mem_simTA
-- name    : GlobalTheory.LKTorus.ratId_mem_simTA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:05:55.112734+00:00
-- url     : https://prove2.me/theorems/e840be5d-4490-5b5d-a9f3-d40806abccb3
-- title:
--   LKTorus: rat Id mem sim TA
-- statement:
--   The LKTorus construction uses the rat Id mem sim TA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdFMapAlgebraMap.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdFMapAlgebraMap.lean#L29-L39

import Mathlib
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSub
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdFMapAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
open GlobalTheory GlobalTheory.LKTorus
variable (L : Type) [Field L] [NumberField L]

theorem GlobalTheory.LKTorus.ratId_mem_simTA (c : L →ₐ[ℚ] L) {a : Lˣ} (ha : a ∈ simT ℚ c) : ratId ℚ L a ∈ simTA L c := by sorry
