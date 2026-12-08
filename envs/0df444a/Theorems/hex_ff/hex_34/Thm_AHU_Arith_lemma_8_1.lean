-- Prove2me | Theorems.hex_ff.hex_34.Thm_AHU_Arith_lemma_8_1
-- name    : AHU.Arith.lemma_8_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:47.507492+00:00
-- url     : https://prove2.me/theorems/ff34bea9-b01b-533c-9cfc-a44a47fbaae1
-- title:
--   Lemma 8.1 — u ↦ (u mod p_i) is a bijection from [0, ∏p_i) onto ∏[0, p_i) for pairwise coprime moduli
-- statement:
--   Let $p_0,\dots,p_{k-1}$ be pairwise relatively prime positive integers, $p=\prod_{i=0}^{k-1}p_i$ and $u_i=u\bmod p_i$. Then $u\mapsto(u_0,\dots,u_{k-1})$ is a one-to-one correspondence between the integers $0\le u<p$ and the tuples $(u_0,\dots,u_{k-1})$ with $0\le u_i<p_i$ for $0\le i<k$.
--
--   Differences from the source:
--   - reading: 'a set of integers which are pairwise relatively prime' with residues 0 ≤ u_i < p_i → 0 < p_i for every i and Pairwise IsCoprime p; reason: the residue ranges 0 ≤ u_i < p_i are nonempty only for positive p_i, and u modulo p_i is the residue in [0, p_i); the moduli of §8.5 are positive
--   - generalization: p_0, …, p_{k−1} (k ≥ 1 implicit) → any k : ℕ, including k = 0; reason: at k = 0 the empty product is p = 1 and the statement is trivially true; every k ≥ 1 is an instance
--   - encoding: one-to-one correspondence u ↔ (u_0, …, u_{k−1}) → Set.BijOn (u ↦ (u % p_i)_i) (Set.Ico 0 p) (Set.univ.pi (i ↦ Set.Ico 0 p_i)), tuples as Fin k → ℤ; reason: same correspondence; Int.emod with a positive modulus is the residue in [0, p_i)
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 8.1, p. 290

import Mathlib

namespace AHU.Arith

/-- Lemma 8.1 (p. 290), Aho, Hopcroft & Ullman (1974): let `p₀, …, p_{k−1}` be pairwise
relatively prime (positive) integers, `p = ∏ p_i` and `u_i = u mod p_i`.  Then
`u ↦ (u₀, …, u_{k−1})` is a one-to-one correspondence between the integers `0 ≤ u < p` and the
tuples `(u₀, …, u_{k−1})` with `0 ≤ u_i < p_i`. -/
theorem lemma_8_1 (k : ℕ) (p : Fin k → ℤ) (hpos : ∀ i, 0 < p i)
    (hcop : Pairwise fun i j => IsCoprime (p i) (p j)) :
    Set.BijOn (fun (u : ℤ) (i : Fin k) => u % p i) (Set.Ico 0 (∏ i, p i))
      (Set.univ.pi fun i => Set.Ico 0 (p i)) := by sorry

end AHU.Arith
