-- Prove2me | Theorems.hex_e6.hex_e8.Thm_RecoveryStorage3SUM_Tradeoff_indep_product_general
-- name    : RecoveryStorage3SUM.Tradeoff.indep_product_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:44:37.189634+00:00
-- url     : https://prove2.me/theorems/e6e86fbd-805e-4694-83ac-ad9e9ab38572
-- title:
--   Lemma 4.7, generalized: $b^K|\prod_k\mathrm{Bad}_k|\le a^K|\prod_k S_k|$
-- statement:
--   Independent coordinates that are all bad, in counting form. This generalizes the independence step of Lemma 4.7 (p.12).
--
--   Let $K\ge0$, and for each $k<K$ let $S_k$ be a finite set of equally likely outcomes with a subset $\mathrm{Bad}_k\subseteq S_k$. Let $a,b\in\mathbb N$ with
--   $$b\,|\mathrm{Bad}_k|\le a\,|S_k|\qquad\text{for every }k<K,$$
--   i.e. each bad event has probability at most $a/b$. Then $\prod_k\mathrm{Bad}_k\subseteq\prod_kS_k$ and
--
--   $$b^K\,\Bigl|\prod_{k<K}\mathrm{Bad}_k\Bigr|\ \le\ a^K\,\Bigl|\prod_{k<K}S_k\Bigr| .$$
--
--   If the $K$ coordinates are drawn independently and uniformly, the joint outcome is uniform on $\prod_kS_k$. The statement then says that all $K$ coordinates are bad with probability at most $(a/b)^K$. In Lemma 4.7 the coordinates are $K$ identically distributed partitions, and an element is isolated in each with probability at least $1/3$, so $a/b=2/3$. The same step, with independent runs as coordinates, underlies the high-probability statements for the $J$ runs. This version allows the coordinates to have different outcome spaces and any rational bound $a/b$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, proof of Lemma 4.7 ('The K partitions are drawn independently, so w.h.p a is isolated in some partition'), p.12; generalized to non-identical coordinates and arbitrary ratio a/b

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Generalization of the independence step in the proof of Lemma 4.7, p.12 (and of the
independent runs in Lemma 4.4 and Corollary 4.11), in counting form: for `K` independent
coordinates with possibly different outcome sets `S_k` and bad sets `Bad_k ⊆ S_k`, each of
relative size at most `a/b` (`b |Bad_k| ≤ a |S_k|`), the tuples that are bad in every coordinate
form at most an `(a/b)^K` fraction: `b^K |∏ Bad_k| ≤ a^K |∏ S_k|`. -/
theorem indep_product_general {α : Type} [DecidableEq α] (K a b : ℕ) (S Bad : Fin K → Finset α)
    (hB : ∀ k, Bad k ⊆ S k) (h : ∀ k, b * (Bad k).card ≤ a * (S k).card) :
    Fintype.piFinset Bad ⊆ Fintype.piFinset S ∧
      b ^ K * (Fintype.piFinset Bad).card ≤ a ^ K * (Fintype.piFinset S).card := by sorry

end RecoveryStorage3SUM.Tradeoff
