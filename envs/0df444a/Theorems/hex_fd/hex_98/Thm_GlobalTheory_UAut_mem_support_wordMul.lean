-- Prove2me | Theorems.hex_fd.hex_98.Thm_GlobalTheory_UAut_mem_support_wordMul
-- name    : GlobalTheory.UAut.mem_support_wordMul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T21:00:15.2652+00:00
-- url     : https://prove2.me/theorems/fd9857bf-a0e6-537b-87bf-c88d1b742b9d
-- title:
--   UAut: mem support word Mul
-- statement:
--   The UAut construction uses the mem support word Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportWordMul.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportWordMul.lean#L42-L47

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_ff.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportWordMul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory GlobalTheory.UAut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.UAut.mem_support_wordMul {w z : List (ℝ → GAd σ J) →₀ ℂ} {m : List (ℝ → GAd σ J)} (hm : m ∈ (wordMul w z).support) :
    ∃ l ∈ w.support, ∃ l' ∈ z.support, m = l ++ l' := by sorry
