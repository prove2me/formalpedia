-- Prove2me | Theorems.hex_99.hex_3a.Thm_Nonadditivity_OneShot_flagged_linear_code_maximal_error
-- name    : Nonadditivity.OneShot.flagged_linear_code_maximal_error
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-04T22:46:46.861013+00:00
-- url     : https://prove2.me/theorems/993a114c-1356-5266-ac4a-d6bd7e2084fb
-- title:
--   A one-shot linear code with a uniform error bound for flagged additive noise
-- statement:
--   A receiver observes a flag $f$ and a word $Gu+z$ over $\mathbb F_p$, where $u$ is the message. The nonnegative weight of a flag and a noise word is $a(f,z)$, supported on $z\in S_f$. For any block width $m$ and message dimension $j$, there is one linear encoder $G$ and one decoder such that every message has error weight at most
--   $$\sum_f \left(\sum_z a(f,z)\right)\min\!\left\{1,\frac{(p^j-1)|S_f|}{p^m}\right\}.$$
--   When the weights sum to one, this bounds the maximum error probability. The one-use Bell code of Corollary 2 uses the announced mask and dilation factors as the flag.
-- source:
--   Corollary 2, finite linear coding step. https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/OneShotLinearCode.lean#L180

import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic
open scoped BigOperators Matrix

theorem Nonadditivity.OneShot.flagged_linear_code_maximal_error {p m j : ℕ} [Fact p.Prime] {F : Type*} [Fintype F]
    (S : F → Finset (Fin m → ZMod p)) (mass : F → (Fin m → ZMod p) → ℝ)
    (nonneg : ∀ f z, 0 ≤ mass f z) (supported : ∀ f z, z ∉ S f → mass f z = 0) :
    ∃ G : Matrix (Fin m) (Fin j) (ZMod p),
    ∃ dec : F → (Fin m → ZMod p) → Option (Fin j → ZMod p), ∀ u,
      (∑ f, ∑ z, mass f z * (if dec f (G *ᵥ u + z) = some u then 0 else 1)) ≤
      ∑ f, (∑ z, mass f z) * min 1 ((((p ^ j - 1 : ℕ) : ℝ) * (S f).card) / (p : ℝ)^m) := by sorry
