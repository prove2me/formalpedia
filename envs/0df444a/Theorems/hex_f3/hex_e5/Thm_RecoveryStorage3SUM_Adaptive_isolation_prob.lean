-- Prove2me | Theorems.hex_f3.hex_e5.Thm_RecoveryStorage3SUM_Adaptive_isolation_prob
-- name    : RecoveryStorage3SUM.Adaptive.isolation_prob
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:05:05.72348+00:00
-- url     : https://prove2.me/theorems/f3e52163-a557-4da9-811a-df2488dd7bdb
-- title:
--   Isolation in some of $K$ independent balanced partitions
-- statement:
--   Let $F$ be a set of elements of $A$, and draw $K$ independent uniformly random balanced partitions $\pi_1,\dots,\pi_K$ of $A$ into $L$ parts. Call $a\in F$ *isolated* in $\pi_k$ if no other element of $F$ lies in the part of $a$. Then
--
--   $$\Pr\bigl[\exists a\in F\ \forall k:\ a\text{ is not isolated in }\pi_k\bigr]\le |F|\left(\frac{|F|}{L}\right)^{K}.$$
--
--   This is the probabilistic core of Lemma 4.7 (p.12): with $|F|\le 2n^\delta\log^2 n$ and $L=\lceil 6n^\delta\log^2n\rceil$ the base is at most $1/3$.
--
--   **Formalization Note.** The law is `unifProb` over `partitionsSpace A K L`.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §4.2, proof of Lemma 4.7, p.12

import Mathlib
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Definitions.hex_20.hex_f8.Def_RecoveryStorage3SUM_Adaptive_Laws

set_option autoImplicit false

namespace RecoveryStorage3SUM.Adaptive

theorem isolation_prob (A : Finset ℤ) (K L : ℕ) (F : Finset A) :
    unifProb (partitionsSpace A K L)
        (fun πs => ∃ a ∈ F, ∀ k : Fin K, ∃ a' ∈ F, a' ≠ a ∧ πs k a' = πs k a) ≤
      (F.card : ℝ) * ((F.card : ℝ) / (L : ℝ)) ^ K := by sorry

end RecoveryStorage3SUM.Adaptive
