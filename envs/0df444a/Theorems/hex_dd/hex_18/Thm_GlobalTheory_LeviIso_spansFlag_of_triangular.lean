-- Prove2me | Theorems.hex_dd.hex_18.Thm_GlobalTheory_LeviIso_spansFlag_of_triangular
-- name    : GlobalTheory.LeviIso.spansFlag_of_triangular
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:34:15.510178+00:00
-- url     : https://prove2.me/theorems/dd18d5ec-8b94-5b19-b0f1-a0d9c7f2da35
-- title:
--   Levi Iso: spans Flag of triangular
-- statement:
--   The Levi Iso construction uses the spans Flag of triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ColumnBlocksSpanFlagOfBlockTriangular.lean#L26-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ColumnBlocksSpanFlagOfBlockTriangular.lean#L26-L38

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_df.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnBlocksSpanFlagOfBlockTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open GlobalTheory GlobalTheory.LeviIso

theorem GlobalTheory.LeviIso.spansFlag_of_triangular (n a : ℕ) (j : Fin a → ℕ) (A B : ∀ i, Matrix (Fin n) (Fin (j i)) ℂ)
    (p q : ∀ k i, Matrix (Fin (j k)) (Fin (j i)) ℂ) (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ))
    (hpq : ∀ k i, i < k → p k i = 0 ∧ q k i = 0) (hA : ∀ i, A i = ∑ k, B k * p k i)
    (hB : ∀ i, B i = ∑ k, A k * q k i) (h : SpansFlag A W) : SpansFlag B W := by sorry
