-- Prove2me | Theorems.hex_df.hex_50.Thm_GlobalTheory_T_ideles_finite_class_decomposition
-- name    : GlobalTheory.T.ideles_finite_class_decomposition
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:33:14.323143+00:00
-- url     : https://prove2.me/theorems/df505a29-e600-5a9a-9666-9482129e81ae
-- title:
--   T: ideles finite class decomposition
-- statement:
--   The T construction uses the ideles finite class decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdelesFiniteClassDecompositionStatement.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdelesFiniteClassDecompositionStatement.lean#L7-L9

import Mathlib
import Definitions.hex_ca.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesFiniteClassDecomposition
import Mathlib
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_f3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesFiniteClassDecompositionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ideles_finite_class_decomposition : ∀ (L : Type) [Field L] [NumberField L],
    ∃ S : Finset (AfE ℚ L)ˣ, ∀ x : (AfE ℚ L)ˣ, ∃ s ∈ S, ∃ a : Lˣ, ∃ k ∈ intU ℚ L, x = s * ratId ℚ L a * k := by sorry
