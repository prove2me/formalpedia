-- Prove2me | Theorems.hex_f0.hex_7a.Thm_GlobalTheory_QuantumMinorCharts_prod_update_sub
-- name    : GlobalTheory.QuantumMinorCharts.prod_update_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:46:08.987173+00:00
-- url     : https://prove2.me/theorems/f07a4acf-35b4-57fa-8c3f-c65b5aafe33e
-- title:
--   Quantum Minor Charts: prod update sub
-- statement:
--   The Quantum Minor Charts construction uses the prod update sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L38-L41

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_b9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfMemZalg
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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

theorem GlobalTheory.QuantumMinorCharts.prod_update_sub {n : ℕ} (f : Fin n → A) (k : Fin n) (y z : A) :
    (List.ofFn (Function.update f k (y - z))).prod =
      (List.ofFn (Function.update f k y)).prod - (List.ofFn (Function.update f k z)).prod := by sorry
