-- Prove2me | Theorems.hex_f5.hex_c8.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_indep_core
-- name    : GlobalTheory.CompanionTheory.Jp.Hgt.indep_core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:56:41.264391+00:00
-- url     : https://prove2.me/theorems/f5c865c1-7d75-5044-9df2-236cf8ba7d38
-- title:
--   Hgt: indep core
-- statement:
--   The Hgt construction uses the indep core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L135-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L135-L186

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_b0.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Hgt
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.Jp.Hgt.indep_core {k : Type} [Field k] (K : GL (Ix n) k) (P R : GL (Fin n) k) (e : Fin n → k)
    (h : P.1 * dBlk K = diagonal e * R.1) (v : Fin n → Ix n → k)
    (hl : ∀ j c, e j = 0 → v j (Sum.inl c) = (P.1 * lowerLeftBlock K) j c)
    (hl' : ∀ j c, e j ≠ 0 → v j (Sum.inl c) = 0)
    (hr : ∀ j c, e j ≠ 0 → v j (Sum.inr c) = (P.1 * dBlk K) j c) : LinearIndependent k v := by sorry
