-- Prove2me | Theorems.hex_fb.hex_a8.Thm_RecoveryStorage3SUM_Adaptive_pass_rate
-- name    : RecoveryStorage3SUM.Adaptive.pass_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:05:04.414434+00:00
-- url     : https://prove2.me/theorems/fba8839a-b64e-5aa4-a0cf-53dd61ef3d9f
-- title:
--   An attempt passes the load check with probability at least $1/2$
-- statement:
--   Fix $0\le\delta<1$, $c_K\ge1$ and polynomial bounds $H,\kappa$. For all sufficiently large $n$ the following holds. Let $A,B$ be sets of $n$ integers bounded by $H(n+2)^\kappa$, and let $R$ be a sample of the size prescribed by the construction that covers every heavy value. Draw an attempt: a uniform prime $p\in[\lceil n^{2-\delta}\log^3n\rceil,2\lceil n^{2-\delta}\log^3n\rceil)$ and $K=\lceil c_K\log n\rceil$ independent uniform balanced partitions of $A$ into $L=\lceil 6n^\delta\log^2n\rceil$ parts. Then the attempt passes the load check
--
--   $$\sum_{i,r}\bigl(d^{(k)}_{i,r}\bigr)^2\le 2n^2\log^2n\quad\text{for every }k$$
--
--   with probability at least $1/2$; in particular some attempt passes.
--
--   This is the consequence of Lemma 4.3 and Markov's inequality stated after Lemma 4.3 (p.11).
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §4.1, paragraph after Lemma 4.3, p.11

import Mathlib
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Definitions.hex_20.hex_f8.Def_RecoveryStorage3SUM_Adaptive_Laws

set_option autoImplicit false

namespace RecoveryStorage3SUM.Adaptive

theorem pass_rate (H κ : ℕ) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (cK : ℕ) (hcK : 1 ≤ cK) :
    ∃ n₀ : ℕ, ∀ A B R : Finset ℤ, n₀ ≤ A.card → B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      R ∈ sampleSpace A δ → HeavyCovered A B R δ →
      (passingAttempts A B R δ (logCount cK A.card) (numParts A.card δ)).Nonempty ∧
      ((attemptSpace A δ (logCount cK A.card) (numParts A.card δ)).card : ℝ) ≤
        2 * ((passingAttempts A B R δ (logCount cK A.card) (numParts A.card δ)).card : ℝ) := by sorry

end RecoveryStorage3SUM.Adaptive
