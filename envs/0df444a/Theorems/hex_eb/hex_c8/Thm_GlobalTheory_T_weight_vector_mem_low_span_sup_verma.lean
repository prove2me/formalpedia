-- Prove2me | Theorems.hex_eb.hex_c8.Thm_GlobalTheory_T_weight_vector_mem_low_span_sup_verma
-- name    : GlobalTheory.T.weight_vector_mem_low_span_sup_verma
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:08:41.685132+00:00
-- url     : https://prove2.me/theorems/ebc81bfb-6abf-520b-80f6-850e0616b7ab
-- title:
--   T: weight vector mem low span sup verma
-- statement:
--   The T construction uses the weight vector mem low span sup verma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightVectorMemLowSpanSupVermaStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightVectorMemLowSpanSupVermaStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4e.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorMemLowSpanSupVerma
import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_20.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorMemLowSpanSupVermaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Automorphic.HarishChandra GlobalTheory.CompanionTheory.PresRho
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weight_vector_mem_low_span_sup_verma : ∀ {n : ℕ} (μ : Fin n → ℤ) (x : U n), IsAdW μ x → x ∈ lowSpanW μ ⊔ vermaIdeal (rhoVec n) := by sorry
