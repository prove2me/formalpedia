-- Prove2me | Theorems.hex_ee.hex_5e.Thm_TarskiQuasiFPT_UpperBound_Recursion_lemma_12_tree
-- name    : TarskiQuasiFPT.UpperBound.Recursion.lemma_12_tree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:08:31.838718+00:00
-- url     : https://prove2.me/theorems/ee5e68fb-971b-5375-a634-bf1f195d83f1
-- title:
--   Lemma 12 (tree form): eliminating one side of an antipodal pair
-- statement:
--   Let $k\ge2$, let $Q$ be a safe query-answer set over $[n]^k$, and let $S^-\subseteq\mathrm{Fix}^-(Q)$, $S^+\subseteq\mathrm{Fix}^+(Q)$ be nonempty sets forming an antipodal set-pair with distinguished (last) coordinate $c$. Let $B\in\mathbb N$ and suppose that, when $\lfloor k/2\rfloor-1\ge1$, some deterministic decision tree finds a solution of every safe labelled function on $[n]^{\lfloor k/2\rfloor-1}$ within $B$ queries. Then there is a deterministic decision tree that, against every safe $g$ consistent with $Q$, makes at most $B+1$ queries, and the extension $Q'$ of $Q$ by the answers of $g$ at the queried points satisfies
--
--   $$S^-\cap\mathrm{Fix}^-(Q')=\emptyset\quad\text{or}\quad S^+\cap\mathrm{Fix}^+(Q')=\emptyset.$$
--
--   This is Lemma 12 of the source with $\mathrm{SafeTarski}^*(n,\lfloor k/2\rfloor-1)$ replaced by the query bound $B$ of a given tree.
-- source:
--   Chen–Gao–Li–Rubinstein–Yannakakis, STOC 2027 submission #403, Lemma 12 (p. 11)

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_e3.hex_d6.Def_TarskiQuasiFPT_UpperBound_Grid
import Definitions.hex_ae.hex_3f.Def_TarskiQuasiFPT_UpperBound_QueryComplexity
import Definitions.hex_8a.hex_5e.Def_TarskiQuasiFPT_UpperBound_QueryAnswerSets

set_option autoImplicit false

open QAlgorithms

namespace TarskiQuasiFPT.UpperBound

/-- Lemma 12, tree form. -/
theorem Recursion.lemma_12_tree {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (c : Fin k)
    (hc : (c : ℕ) + 1 = k)
    (Q : QASet n k) (hQ : IsSafeQA Q) (Sm Sp : Finset (Point n k))
    (hSm : Sm ⊆ FixMinus Q) (hSp : Sp ⊆ FixPlus Q)
    (hSm_ne : Sm.Nonempty) (hSp_ne : Sp.Nonempty) (hanti : IsAntipodal c Sm Sp) (B : ℕ)
    (hB : 1 ≤ k / 2 - 1 →
      ∃ U : DecisionTree (Point n (k / 2 - 1)) (Point n (k / 2 - 1) × Label) (Point n (k / 2 - 1)),
        ∀ g : Point n (k / 2 - 1) → Point n (k / 2 - 1) × Label, IsSafe g →
          IsSolution g (U.eval g) ∧ U.queries g ≤ B) :
    ∃ T : DecisionTree (Point n k) (Point n k × Label) Unit,
      ∀ g : Point n k → Point n k × Label, IsSafe g → Consistent g Q →
        T.queries g ≤ B + 1 ∧
        (Sm ∩ FixMinus (extendQA Q g (queriedPoints T g)) = ∅ ∨
          Sp ∩ FixPlus (extendQA Q g (queriedPoints T g)) = ∅) := by sorry

end TarskiQuasiFPT.UpperBound
