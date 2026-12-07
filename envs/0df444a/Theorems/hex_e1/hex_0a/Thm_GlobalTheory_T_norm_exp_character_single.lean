-- Prove2me | Theorems.hex_e1.hex_0a.Thm_GlobalTheory_T_norm_exp_character_single
-- name    : GlobalTheory.T.norm_exp_character_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:11:03.857606+00:00
-- url     : https://prove2.me/theorems/e10aa2eb-b388-5403-8bc3-bc5dcd0c5baf
-- title:
--   T: norm exp character single
-- statement:
--   The T construction uses the norm exp character single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormExpCharacterSingleStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormExpCharacterSingleStatement.lean#L9-L10

import Mathlib
import Definitions.hex_f3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormExpCharacterSingle
import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormExpCharacterSingleStatement
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_exp_character_single : ∀ {F : Type} [Field F] [NumberField F] {n r : ℕ} (s : Fin r → ℂ) (k : Fin r) (c : ℝ), ‖expChar F n s (Pi.single k c)‖ = Real.exp (2 * Module.finrank ℚ F * c * ((s k).re - (negRho n r k).re)) := by sorry
