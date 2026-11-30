-- Prove2me | Theorems.hex_e2.hex_da.Thm_FoundationsML_MultiClass_adaboost_mr_one_error_le_ranking_loss
-- name    : FoundationsML.MultiClass.adaboost_mr_one_error_le_ranking_loss
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:20:02.222394+00:00
-- url     : https://prove2.me/theorems/e2da941b-94fd-5fa1-93c2-d8a9c247bd04
-- title:
--   One-error $\le(k-1)\cdot$ ranking loss (Schapire–Singer Theorem 7)
-- statement:
--   This is Theorem 7 of Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3):297–336, 1999, p. 26 (Section 9). It relates the one-error of the highest-ranked label to the ranking loss of AdaBoost.MR. Chapter 9 of Mohri, Rostamizadeh and Talwalkar cites this paper for AdaBoost.MR.
--
--   **Setting.** There are $k$ labels, $\mathcal Y=\{1,\dots,k\}$. An observation is a pair $(x,Y)$ whose label set $Y$ is neither empty nor all of $\mathcal Y$. A real-valued ranking function $f(x,\ell)$ ranks the labels, and $H^1(x)$ is a highest-ranked label, that is, a maximizer of $f(x,\cdot)$. The ranking loss of $f$ with respect to a distribution $\mathcal D$ on observations is
--   $$\mathrm{rloss}_{\mathcal D}(f)=\mathbb E\left[\frac{\big|\{(\ell_0,\ell_1)\in(\mathcal Y\setminus Y)\times Y:\ f(x,\ell_1)\le f(x,\ell_0)\}\big|}{|Y|\cdot|\mathcal Y\setminus Y|}\right],$$
--   the expected fraction of misordered (irrelevant, relevant) label pairs. The one-error is $\text{one-err}_{\mathcal D}(H^1)=\Pr[H^1(x)\notin Y]$.
--
--   **Statement.** For every (finitely supported) distribution $\mathcal D$ over such observations,
--   $$\text{one-err}_{\mathcal D}(H^1)\le(k-1)\,\mathrm{rloss}_{\mathcal D}(f).$$
--
--   So a ranking learner with small ranking loss, such as AdaBoost.MR, also yields a good single-label classifier.
--
--   **Formalization Note.** The distribution is a family of nonnegative weights $D_i$ on $m$ observations $(x_i,Y_i)$. Each observation is represented by its score vector $f(x_i,\cdot)$, its label set $Y_i$, and a maximizing label $H^1(x_i)$.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), p. 26, Section 9, Theorem 7. Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6 (AdaBoost.MR)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem adaboost_mr_one_error_le_ranking_loss (k m : ℕ) (D : Fin m → ℝ) (hD : ∀ i, 0 ≤ D i) (f : Fin m → Fin k → ℝ)
    (Y : Fin m → Finset (Fin k)) (hY : ∀ i, (Y i).Nonempty) (hYc : ∀ i, Y i ≠ univ)
    (H1 : Fin m → Fin k) (hH1 : ∀ i ℓ, f i ℓ ≤ f i (H1 i)) :
    ∑ i, D i * (if H1 i ∈ Y i then 0 else 1) ≤
      ((k : ℝ) - 1) * ∑ i, D i *
        ((((univ \ Y i) ×ˢ Y i).filter (fun p => f i p.2 ≤ f i p.1)).card /
          (((Y i).card : ℝ) * ((univ \ Y i).card : ℝ))) := by sorry

end FoundationsML.MultiClass
