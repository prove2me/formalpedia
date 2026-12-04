-- Prove2me | Theorems.hex_ef.hex_f6.Thm_ARGFContract_Hardness_zuckerman_explicit_disperser
-- name    : ARGFContract.Hardness.zuckerman_explicit_disperser
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-03T11:51:09.263658+00:00
-- url     : https://prove2.me/theorems/eff6bec3-35f6-58c1-a563-e1edd15a0584
-- title:
--   Explicit dispersers with logarithmic degree for constant entropy rate (Zuckerman 2007, Theorem 1.9, weakened)
-- statement:
--   **Explicit dispersers for constant entropy rate.** Fix an integer $q \ge 1$. There are integers $c, k, \ell_0$ such that for every integer $\ell \ge \ell_0$ there are a threshold $n_0$, functions $m(n)$ and $D(n)$, maps
--   $$\Gamma_n : [2^n] \times [D(n)] \to [2^{m(n)}],$$
--   and a polynomial-time computable function $f$ on bit strings (one multi-stack machine with finite stack alphabets), such that for every $n \ge n_0$:
--
--   1. $n \le k\, m(n)$;
--   2. $D(n)\,\ell \le c\, n$;
--   3. every $X \subseteq [2^n]$ with $|X|^q \ge 2^n$ satisfies $2^{m(n)} \le 2^{\ell}\,|\Gamma_n(X \times [D(n)])|$;
--   4. on the input consisting of $2^n$ ones, $f$ outputs $m(n)$ ones, a zero, $D(n)$ ones, a zero, and then the neighbour table: for $x$ in increasing order, and for $y$ in increasing order within each $x$, the $m(n)$ binary digits of $\Gamma_n(x,y)$, least significant first.
--
--   In the language of dispersers, $\Gamma_n$ is a $(K = N^{1/q},\, s = 2^{-\ell})$-disperser with $N = 2^n$, $M = 2^{m}$, $m = \Omega(n)$ and degree $D = O(n/\log s^{-1})$, where the implied constants depend on $q$ only, and the whole graph is constructible in time polynomial in $N$.
--
--   **Formalization Note.** Zuckerman, *Theory of Computing* 3 (2007), Definition 1.8 (p. 106): "We say DIS is a (K, s)-disperser if, for any X ⊆ [N] with |X| ≥ K, |Γ(X)| ≥ sM." Theorem 1.9 (p. 106, restated p. 115): "For all constant α, δ > 0 and s = s(n) > 0, there is an efficient family of strong (K = N^δ, s)-dispersers DIS : [N = 2^n] × [D] → [M = 2^m] such that D = O(n/ log s^{−1}) and m ≥ (1 − α)δn." That the constant in the degree bound does not depend on $s$ is the reading stated on p. 116: "of degree D ≤ c(log N)/ log s^{−1}, for some c = c(ε)."
--
--   This statement is a weakening of the printed theorem: $\delta = 1/q$, $\alpha = 1/2$ (so $m \ge n/(2q)$ and one may take $k = 2q$), $s = 2^{-\ell}$ constant in $n$, no strongness, and only the property the paper calls "polynomial-time constructible" (Definition 2.5, p. 108: the graph is constructible in time polynomial in the number of vertices) instead of efficiency in $\log N + \log D$. The thresholds $\ell_0$ and $n_0$ absorb the conditions that $\log s^{-1}$ and $n$ be large. The cited theorem's proof rests on additive-combinatorics condensers and random walks on expanders, which are not formalized here. The statement is used to derive the $n^{1-\delta}$ inapproximability of maximum independent set from a constant-gap graph reduction.
-- source:
--   D. Zuckerman, "Linear degree extractors and the inapproximability of max clique and chromatic number", Theory of Computing 3 (2007), 103-128, Definition 1.8 and Theorem 1.9, p. 106 (restated p. 115), https://theoryofcomputing.org/articles/v003a006/ . Cited for the hardness of maximum independent set in STOC 2027 submission 348.

import Definitions.hex_04.hex_f6.Def_Grunbaum2003_ContainmentPolyTime
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic

namespace ARGFContract.Hardness

theorem zuckerman_explicit_disperser (q : ℕ) (hq : 0 < q) :
    ∃ c k ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ →
      ∃ (n₀ : ℕ) (m D : ℕ → ℕ)
        (Γ : (n : ℕ) → Fin (2 ^ n) → Fin (D n) → Fin (2 ^ m n))
        (f : List Bool → List Bool),
        Grunbaum2003.ContainmentPolyTime f ∧
        ∀ n : ℕ, n₀ ≤ n →
          n ≤ k * m n ∧
          D n * ℓ ≤ c * n ∧
          (∀ X : Finset (Fin (2 ^ n)), 2 ^ n ≤ X.card ^ q →
            2 ^ m n ≤ 2 ^ ℓ * (X.biUnion fun x => Finset.univ.image (Γ n x)).card) ∧
          f (List.replicate (2 ^ n) true) =
            List.replicate (m n) true ++ false ::
              (List.replicate (D n) true ++ false ::
                (List.ofFn fun x : Fin (2 ^ n) =>
                  (List.ofFn fun y : Fin (D n) =>
                    List.ofFn fun i : Fin (m n) => (Γ n x y).val.testBit i.val).flatten).flatten) := by
  sorry

end ARGFContract.Hardness
