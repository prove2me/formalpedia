-- Prove2me | Theorems.hex_fd.hex_d7.Thm_ColourApproxDecode_lemma_4
-- name    : ColourApproxDecode.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:55.369235+00:00
-- url     : https://prove2.me/theorems/fdd738d4-4c38-5759-ae0f-719193040665
-- title:
--   Lemma 4 — some offset admits an $M$-portal respecting $E'$ with $|E'|\le(1+22\log L/(3M))|E|$
-- statement:
--   Given any syndrome $S$, any $M$ (a power of two) and any error-set $E$ generating $S$, there is an offset $o\in[-L]\times[-L]$ ($L=2^\ell$, logarithm base 2) such that $R_0$ has an $M$-portal respecting error-set $E'$ generating $S$ with
--   $$|E'|\le\Bigl(1+\frac{22\log L}{3M}\Bigr)|E|.$$
--   Moreover, if every error of $E$ lies in the syndrome box, this $E'$ lies inside $R_0$ (from the proof's $E'=(E\setminus F)\oplus\bigoplus_{f\in F}E_f$).
--
--   Differences from the source:
--   - generalization: the conclusion of Lemma 4 → the conclusion plus a companion clause: if every error of E lies in the syndrome box, E′ (same offset) has all its nodes in R₀; reason: the proof's E′ = (E \ F) ⊕ ⨁ E_f with E_f inside the two rhombuses meeting f (Lemma 10) gives it; the proof of Proposition 2 needs it to compare with Lemma 3's sets inside R₀
--   - encoding: log L → Real.logb 2 (2^ℓ), L = 2^ℓ with ℓ ≥ 1; reason: all logarithms in the paper are base 2 (p. 4)
--   - reading: level-i portal error = boundary error with all of its checks in level-i portal tiles (p. 5) → only the nodes of the error inside R₀ must lie in portal tiles; nodes outside R₀ are in no rhombus and unconstrained; reason: boundary convention at R₀'s outer boundary, from the paper: p. 5 says that when a rhombus has fewer than M tiles per side 'all boundary errors are portal errors', and the proof of Lemma 10 (p. 9) says a rhombus with a forbidden error has M + 1 portal tiles per side; under the literal reading an error crossing R₀'s outer boundary would be forbidden for every M (e.g. L = 4, M = 64, offset (−1,−1), the down face at (−2,2)), and Lemma 10's bound 11L/(3·2^i·M) < 1 would then fail
-- source:
--   Mark Walters, Approximately Decoding the Colour Code, arXiv:2606.18035v1, Lemma 4, p. 5

import Mathlib
import Definitions.hex_7d.hex_18.Def_ColourApproxDecode_RhombusTree

set_option autoImplicit false

namespace ColourApproxDecode

/-- **Lemma 4** (arXiv:2606.18035v1, p. 5; proof p. 9-10). Let `L = 2^ℓ` and `M` a power of two.
For every error-set `E` (generating `S = syndrome E`) there is an offset `o ∈ [-L] × [-L]` and an
`M`-portal respecting (for `o`) error-set `E'` generating `S` with
`|E'| ≤ (1 + 22 log L / (3M)) |E|`; moreover, if every error of `E` lies in the syndrome box, this
`E'` lies inside `R₀`. -/
theorem lemma_4 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (M : ℕ) (hM : IsPow2 M) (E : Finset Tri) :
    ∃ o ∈ offsets ℓ, ∃ E' : Finset Tri,
      IsPortalRespecting ℓ o M E' ∧ syndrome E' = syndrome E ∧
      (E'.card : ℝ) ≤ (1 + 22 * Real.logb 2 (2 ^ ℓ) / (3 * M)) * E.card ∧
      ((∀ t ∈ E, verts t ⊆ syndromeBox (2 ^ ℓ)) → ∀ t ∈ E', ∀ p ∈ verts t, InR0 ℓ o p) := by sorry

end ColourApproxDecode
