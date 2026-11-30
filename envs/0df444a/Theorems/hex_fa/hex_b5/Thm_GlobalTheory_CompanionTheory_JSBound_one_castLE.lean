-- Prove2me | Theorems.hex_fa.hex_b5.Thm_GlobalTheory_CompanionTheory_JSBound_one_castLE
-- name    : GlobalTheory.CompanionTheory.JSBound.one_castLE
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:51:57.273303+00:00
-- url     : https://prove2.me/theorems/fab50d8f-69fb-5cca-a1ed-02b16ee7b46e
-- title:
--   JSBound: one cast LE
-- statement:
--   The JSBound construction uses the one cast LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnMirabolicHolds.lean#L123-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnMirabolicHolds.lean#L123-L129

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_c2.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnMirabolicHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Iwasawa PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSBound
variable {F : Type} [Field F] {n : ℕ}

theorem GlobalTheory.CompanionTheory.JSBound.one_castLE {k : ℕ} (hk : k + 1 ≤ n) (i j : Fin (k + 1)) :
    (1 : Matrix (Fin n) (Fin n) F) (Fin.castLE hk i) (Fin.castLE hk j) =
      (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) F) i j := by sorry
