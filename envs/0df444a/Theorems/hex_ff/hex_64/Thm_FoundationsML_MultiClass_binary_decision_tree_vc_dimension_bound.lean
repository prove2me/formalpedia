-- Prove2me | Theorems.hex_ff.hex_64.Thm_FoundationsML_MultiClass_binary_decision_tree_vc_dimension_bound
-- name    : FoundationsML.MultiClass.binary_decision_tree_vc_dimension_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:19:57.34216+00:00
-- url     : https://prove2.me/theorems/ff64fb8c-2fa4-4796-887a-df72d6d23396
-- title:
--   VC-dimension of decision trees with $n$ nodes is $O(n\log N)$ (Exercise 9.5)
-- statement:
--   This is Exercise 9.5 of Mohri, Rostamizadeh and Talwalkar: *the VC-dimension of a binary decision tree with $n$ nodes in dimension $N$ is in $O(n\log N)$.* We formalize it with binary features, as an explicit bound.
--
--   Let $\mathcal H_{N,n}$ be the set of classifiers $\{0,1\}^N\to\{0,1\}$ computed by binary decision trees with at most $n$ nodes. Each internal node tests one of the $N$ binary features, and each leaf carries a label. Let $\Pi_{\mathcal H}(m)$ be the growth function of Definition 3.6: the maximum number of dichotomies that $\mathcal H$ realizes on $m$ points.
--
--   **Statement.** If $\mathcal H_{N,n}$ shatters some set of $m$ points, that is, $\Pi_{\mathcal H_{N,n}}(m)=2^m$, then
--   1. $2^m\le (N+3)^n$;
--   2. $m\le n\log_2(N+3)$;
--   3. if $N\ge2$, then $m\le 3\,n\log_2 N$.
--
--   Consequently $\mathrm{VCdim}(\mathcal H_{N,n})\le 3n\log_2 N=O(n\log N)$ for $N\ge 2$.
--
--   The bound shows that the capacity of decision trees grows only linearly in the number of nodes and logarithmically in the number of features. Combined with the VC-dimension generalization bounds of Chapter 3, it controls the estimation error of tree classifiers.
--
--   **Formalization Note.** The exercise does not fix the type of node questions. With binary (categorical) features, the $O(n\log N)$ claim holds as stated. For real features with threshold questions $x_i\le\theta$ and $N=1$, a tree with $n$ nodes shatters about $n/2$ points while $n\log N=0$, so the logarithmic dependence on $N$ alone cannot hold in that reading. The growth function is the book's `FoundationsML.RademacherVC.GrowthFunction`, and $n$ counts all nodes.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Exercise 9.5, p. 237 (PDF p. 255); growth function Definition 3.6, p. 34

import Mathlib
import Definitions.hex_0d.hex_09.Def_FoundationsML_MultiClass_BinaryFeatureTree
import Definitions.hex_50.hex_05.Def_FoundationsML_RademacherVC_GrowthFunction

open FoundationsML.RademacherVC

namespace FoundationsML.MultiClass

theorem binary_decision_tree_vc_dimension_bound (N n m : ℕ) (hm : GrowthFunction (binTreeClass N n) m = 2 ^ m) :
    2 ^ m ≤ (N + 3) ^ n ∧ (m : ℝ) ≤ n * Real.logb 2 (N + 3) ∧
      (2 ≤ N → (m : ℝ) ≤ 3 * n * Real.logb 2 N) := by sorry

end FoundationsML.MultiClass
