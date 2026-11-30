-- Prove2me | Theorems.hex_de.hex_d5.Thm_RecoveryStorage3SUM_Tradeoff_heavy_count
-- name    : RecoveryStorage3SUM.Tradeoff.heavy_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:46:56.463027+00:00
-- url     : https://prove2.me/theorems/ded5ba1d-24ea-5483-9379-3ff0a89a6ee3
-- title:
--   Heavy values: $|H|\cdot M\le|A||B|$
-- statement:
--   Number of heavy values (Section 3, heavy and light values; used in Lemma 4.1).
--
--   Let $A,B\subseteq\mathbb Z$ be finite and, for $s\in\mathbb Z$, let $\mathrm{count}(s)=|\{a\in A:s-a\in B\}|$. Let $M\ge0$ and let $H$ be a finite set of values that are *heavy*, i.e. $\mathrm{count}(s)\ge M$ for every $s\in H$. Then
--
--   $$|H|\cdot M\le|A|\,|B|.$$
--
--   With $|A|=|B|=n$ and threshold $M=n^{\delta}\log^2 n$, there are at most $n^{2-\delta}/\log^2 n$ heavy values. This is consistent with the fact that the marked set $C^\star$ of size at most $3n^{2-\delta}$ can cover all of them.
--
--   **Formalization Note** The threshold $M$ is a natural number.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 3 (heavy/light values) and Section 4.1 (Lemma 4.1), pp.4-10

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 3 and Lemma 4.1, pp.4, 10: if every value `s ∈ H` is heavy, i.e. has at least `M`
representations `count(s) = |{a ∈ A : s - a ∈ B}| ≥ M`, then `|H| · M ≤ |A| |B|`; in particular
there are at most `n² / (n^δ log² n)` heavy values. -/
theorem heavy_count (A B H : Finset ℤ) (M : ℕ)
    (hH : ∀ s ∈ H, M ≤ (A.filter (fun a => s - a ∈ B)).card) :
    H.card * M ≤ A.card * B.card := by sorry

end RecoveryStorage3SUM.Tradeoff
