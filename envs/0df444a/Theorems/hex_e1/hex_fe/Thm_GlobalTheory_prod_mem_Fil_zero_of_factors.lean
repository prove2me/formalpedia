-- Prove2me | Theorems.hex_e1.hex_fe.Thm_GlobalTheory_prod_mem_Fil_zero_of_factors
-- name    : GlobalTheory.prod_mem_Fil_zero_of_factors
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:14:45.264138+00:00
-- url     : https://prove2.me/theorems/e1fe2f5f-da13-5d48-9718-db4ecc6643b0
-- title:
--   Global Theory: prod mem Fil zero of factors
-- statement:
--   The Global Theory construction uses the prod mem Fil zero of factors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdDegreeOfNotMemFilTwo.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdDegreeOfNotMemFilTwo.lean#L7-L17

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDegreeOfNotMemFilTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC
open GlobalTheory

theorem GlobalTheory.prod_mem_Fil_zero_of_factors {l : ℕ} [Fact l.Prime] (P : LocPrime l) (K : FinExt l) {ι : Type}
    (s : Finset ι) (x : ι → P.R.BdR) (h : ∀ i ∈ s, x i ∈ (P.PD K).Fil 0) :
    (∏ i ∈ s, x i) ∈ (P.PD K).Fil 0 := by sorry
