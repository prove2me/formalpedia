-- Prove2me | Theorems.hex_e9.hex_4b.Thm_GlobalTheory_TsenCount_natDegree_eval_le
-- name    : GlobalTheory.TsenCount.natDegree_eval_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:58:21.976189+00:00
-- url     : https://prove2.me/theorems/e94b4a10-1135-47f7-870c-3f0f8e35e0ba
-- title:
--   Tsen Count: nat Degree eval le
-- statement:
--   The Tsen Count construction uses the nat Degree eval le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroZeroFormPolynomialIsAlgClosed.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroZeroFormPolynomialIsAlgClosed.lean#L61-L69

import Mathlib
import Definitions.hex_36.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroCommonZeroOfIsHomogeneousStatement
import Definitions.hex_8e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroZeroFormPolynomialIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
open GlobalTheory.TsenCount
open Polynomial
variable {σ k : Type} [CommRing k]

theorem GlobalTheory.TsenCount.natDegree_eval_le {n d N D : ℕ} {f : MvPolynomial (Fin n) k[X]} (hf : f.IsHomogeneous d)
    (hD : ∀ s ∈ f.support, (MvPolynomial.coeff s f).natDegree ≤ D)
    (x : Fin n → k[X]) (hx : ∀ i, (x i).natDegree ≤ N) :
    (MvPolynomial.eval x f).natDegree ≤ D + d * N := by sorry
