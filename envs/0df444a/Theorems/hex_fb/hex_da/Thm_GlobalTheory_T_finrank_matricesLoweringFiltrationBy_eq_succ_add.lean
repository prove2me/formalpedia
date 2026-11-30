-- Prove2me | Theorems.hex_fb.hex_da.Thm_GlobalTheory_T_finrank_matricesLoweringFiltrationBy_eq_succ_add
-- name    : GlobalTheory.T.finrank_matricesLoweringFiltrationBy_eq_succ_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:34:18.873736+00:00
-- url     : https://prove2.me/theorems/fbda4e00-9427-5284-8b6e-959d7787112c
-- title:
--   T: finrank matrices Lowering Filtration By eq succ add
-- statement:
--   The T construction uses the finrank matrices Lowering Filtration By eq succ add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FinrankMatricesLoweringFiltrationByEqSuccAddStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FinrankMatricesLoweringFiltrationByEqSuccAddStatement.lean#L6-L7

import Mathlib
import Definitions.hex_2d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinrankMatricesLoweringFiltrationByEqSuccAdd
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_b8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinrankMatricesLoweringFiltrationByEqSuccAddStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_matricesLoweringFiltrationBy_eq_succ_add : ∀ (n m : ℕ) (W : ℕ → Submodule ℂ (Fin n → ℂ)) (r : ℕ → ℕ) (U : ∀ b, Matrix (Fin n) (Fin (r b)) ℂ), Biorth r m U (fun b => (U b)ᴴ) → (∀ k y, y ∈ W k ↔ ∀ b, k ≤ b → (U b)ᴴ *ᵥ y = 0) → ∀ c, Module.finrank ℂ (lowers W c) = Module.finrank ℂ (lowers W (c + 1)) + ∑ b ∈ Finset.range m, r b * r (b + c + 1) := by sorry
