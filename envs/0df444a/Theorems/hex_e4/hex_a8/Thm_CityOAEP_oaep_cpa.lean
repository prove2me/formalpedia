-- Prove2me | Theorems.hex_e4.hex_a8.Thm_CityOAEP_oaep_cpa
-- name    : CityOAEP.oaep_cpa
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:53.945991+00:00
-- url     : https://prove2.me/theorems/e4a89d8b-2a38-579d-afcd-c710f9a656dd
-- title:
--   OAEP is IND-CPA under one-wayness
-- statement:
--   Let $F$ be a correct trapdoor-permutation family on $(M\times Z)\times R$. For all $q_G,q_H$ and every adversary $A$ making at most $q_G$ $G$-queries, $q_H$ $H$-queries and no decryption queries,
--   $$\mathrm{Adv}^{\mathrm{cpa}}_{\mathrm{OAEP}}(A)\le 2\,\mathrm{Adv}^{\mathrm{ow}}(\mathsf{owRed}(A))+\frac{2q_G}{|R|},$$
--   where $\mathsf{owRed}(A)$ runs $A$ with the inversion instance as challenge ciphertext and searches the logged $(G,H)$ query pairs for a preimage.
--
--   **Formalization Note** $M,Z,R$ are finite additive groups (bit strings with XOR are the case of $\mathbb F_2$-vector spaces). Probabilities are normalized counts over finite coin types (`prob`). The random oracles are uniformly random functions sampled with the game's coins. Budgets are enforced by the game: only the first $q_G,q_{H'},q_H,q_D$ queries of each kind are answered. The advantage is $|\Pr[A\to1\mid b=0]-\Pr[A\to1\mid b=1]|=2|\Pr[\text{win}]-\tfrac12|$, so every term of the paper's bound is doubled. The reductions are fixed definitions in `Def_CityOAEP`, applied to the quantified $F$ and $A$.
-- source:
--   M. Bellare, P. Rogaway, Optimal asymmetric encryption, EUROCRYPT 1994, https://cseweb.ucsd.edu/~mihir/papers/oaep.pdf (Theorem 6.1, via Theorem 4.1; stated here in the standard additive form)

import Mathlib
import Definitions.hex_67.hex_5e.Def_CityOAEP

namespace CityOAEP

/-- **OAEP is IND-CPA under one-wayness** (Bellare–Rogaway 1994, semantic security of OAEP
in the random-oracle model). For a correct trapdoor permutation `F` and every adversary
`A` with at most `qG` answered `G`-queries, `qH` answered `H`-queries and no decryption
queries, `Adv^{cpa}(A) ≤ 2 · Adv^{ow}(owRed A) + 2 qG / |R|`, where the fixed inverter
`owRed` runs `A` on the instance as challenge and searches the `qG · qH` logged query
pairs. -/
theorem oaep_cpa {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
    [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]
    (F : TDP (Dom M Z R)) (hF : F.Correct) (qG qH : ℕ)
    (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) :
    advOAEP F qG qH 0 A ≤
      2 * advOW F (owRed F qG qH 0 A) + 2 * (qG : ℝ) / Fintype.card R := by
  sorry

end CityOAEP
