-- Prove2me | Theorems.hex_e6.hex_c4.Thm_GlobalTheory_QuantumMinorCharts_Tm_rel
-- name    : GlobalTheory.QuantumMinorCharts.Tm_rel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:47:58.334293+00:00
-- url     : https://prove2.me/theorems/e6c42874-efe6-56cc-8e9a-13f2b8754cc7
-- title:
--   Quantum Minor Charts: Tm rel
-- statement:
--   The Quantum Minor Charts construction uses the Tm rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L106-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L106-L123

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_b9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfMemZalg
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QuantumMinorCharts
open Equiv Formalism.REAL
variable {A : Type} [Ring A]
variable [Algebra ℂ A] {n : ℕ}

theorem GlobalTheory.QuantumMinorCharts.Tm_rel {e : Fin n → Fin n → A} (he : GlRel e) (v : ℂ) (a b c d : Fin n) :
    Tm e v a c * Tm e (v - 1) b d + Tm e v a d * Tm e (v - 1) b c
      - (Tm e v b c * Tm e (v - 1) a d + Tm e v b d * Tm e (v - 1) a c) = 0 := by sorry
