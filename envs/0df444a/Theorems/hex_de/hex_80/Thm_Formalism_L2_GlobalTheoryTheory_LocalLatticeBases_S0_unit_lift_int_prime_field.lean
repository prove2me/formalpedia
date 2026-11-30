-- Prove2me | Theorems.hex_de.hex_80.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_unit_lift_int_prime_field
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.unit_lift_int_prime_field
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:48:37.915001+00:00
-- url     : https://prove2.me/theorems/de803771-2cec-5d36-a5a8-76f10ef4c549
-- title:
--   S0: unit lift int prime field
-- statement:
--   The S0 construction uses the unit lift int prime field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/LocalDiamondOfSplitIdempotent.lean#L36-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/LocalDiamondOfSplitIdempotent.lean#L36-L47

import Definitions.hex_42.hex_8f.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_ComplexSpanBlockActionStable
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_36.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_ComplementSmulLocalExtensionMatrix
import Definitions.hex_42.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_LocalDiamondOfSplitIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open NumberField IsDedekindDomain Formalism.UG Classical Matrix Formalism.BasicNotions Formalism.L2.Forms
open scoped TensorProduct

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.unit_lift_int_prime_field {K : Type} [Field K] [Fintype K] {p : ℕ} (hp : p.Prime) (hK : Fintype.card K = p) (a : Kˣ) :
    ∃ k : ℤ, (k : K) = a ∧ ¬ (p : ℤ) ∣ k := by sorry
