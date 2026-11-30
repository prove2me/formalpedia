-- Prove2me | Theorems.hex_f2.hex_32.Thm_GlobalTheory_SkewCount_trace_coord
-- name    : GlobalTheory.SkewCount.trace_coord
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:10:52.457622+00:00
-- url     : https://prove2.me/theorems/f232b8d1-7660-5aa9-ae58-edb90907198c
-- title:
--   Skew Count: trace coord
-- statement:
--   The Skew Count construction uses the trace coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraFiniteCard.lean#L137-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraFiniteCard.lean#L137-L160

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_76.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraFiniteCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SkewCount
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
variable (τ : R →+* R) (k : Subring R) (w v : R)

theorem GlobalTheory.SkewCount.trace_coord (hk : ∀ x ∈ k, τ x = x) (hw : w + τ w = 1) (H' : Matrix n n R)
    (hH' : ∀ i j, τ (H' j i) = H' i j) (f : n × n → k) (γ : n × n → k)
    (hγ : ∀ p, (γ p : R) = bet τ v (H' p.2 p.1 * (1 - w))) :
    (∑ p, (f p : R) * (γ p : R)) =
      (∑ a, ∑ b, H' a b * ((f (b, a) : R) * (1 - w) - (f (a, b) : R) * w)) * v := by sorry
