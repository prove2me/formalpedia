-- Prove2me | Theorems.hex_ef.hex_00.Thm_CityOAEP_oaep_pdow_cca
-- name    : CityOAEP.oaep_pdow_cca
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:54.156995+00:00
-- url     : https://prove2.me/theorems/ef009a31-1be4-5db6-af49-0370749a931e
-- title:
--   OAEP is IND-CCA2 under set partial-domain one-wayness
-- statement:
--   Let $F$ be a correct trapdoor-permutation family on $(M\times Z)\times R$. For all $q_G,q_H,q_D$ and every adversary $A$ making at most $q_G$ $G$-queries, $q_H$ $H$-queries and $q_D$ decryption queries,
--   $$\mathrm{Adv}^{\mathrm{cca}}_{\mathrm{OAEP}}(A)\le 2\,\mathrm{Adv}^{\mathrm{s\text{-}pd\text{-}ow}}_{q_H}(\mathsf{pdRed}(A))+\frac{2(3q_Dq_G+q_D^2+4q_D+q_G)}{|R|}+\frac{4q_D}{|Z|},$$
--   where $\mathsf{pdRed}(A)$ runs $A$ with the inversion instance as challenge ciphertext, answers decryption queries with the plaintext extractor over the $G$- and $H$-logs, and outputs the list of $A$'s $H$-queries.
--
--   **Formalization Note** $M,Z,R$ are finite additive groups (bit strings with XOR are the case of $\mathbb F_2$-vector spaces). Probabilities are normalized counts over finite coin types (`prob`). The random oracles are uniformly random functions sampled with the game's coins. Budgets are enforced by the game: only the first $q_G,q_{H'},q_H,q_D$ queries of each kind are answered. The advantage is $|\Pr[A\to1\mid b=0]-\Pr[A\to1\mid b=1]|=2|\Pr[\text{win}]-\tfrac12|$, so every term of the paper's bound is doubled. The reductions are fixed definitions in `Def_CityOAEP`, applied to the quantified $F$ and $A$.
-- source:
--   E. Fujisaki, T. Okamoto, D. Pointcheval, J. Stern, RSA-OAEP is secure under the RSA assumption, CRYPTO 2001 / J. Cryptology 17(2), 2004, https://eprint.iacr.org/2000/061 (Theorem 1); cf. G. Barthe, B. Grégoire, Y. Lakhnech, S. Zanella-Béguelin, Beyond provable security: verifiable IND-CCA security of OAEP, CT-RSA 2011, https://doi.org/10.1007/978-3-642-19074-2_13. The polynomial is a conservative restatement dominating the FOPS01 bound; BGLZ11 state slightly different terms.

import Mathlib
import Definitions.hex_67.hex_5e.Def_CityOAEP

namespace CityOAEP

/-- **OAEP is IND-CCA2 under set partial-domain one-wayness** (Fujisaki–Okamoto–Pointcheval–
Stern 2001, Theorem 1; the polynomial is a conservative restatement: FOPS01 and the
machine-checked proof of Barthe–Grégoire–Lakhnech–Zanella-Béguelin, CT-RSA 2011, state
slightly different terms). For a correct trapdoor permutation `F` and every
adversary `A` with at most `qG`, `qH` answered `G`-, `H`-queries and `qD` answered
decryption queries,
`Adv^{cca}(A) ≤ 2 · Adv^{s-pd-ow}_{qH}(pdRed A) + 2 (3 qD qG + qD² + 4 qD + qG) / |R|
+ 4 qD / |Z|`, where the fixed inverter `pdRed` answers decryption queries with the
plaintext extractor and outputs `A`'s `H`-queries. -/
theorem oaep_pdow_cca {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
    [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]
    (F : TDP (Dom M Z R)) (hF : F.Correct) (qG qH qD : ℕ)
    (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) :
    advOAEP F qG qH qD A ≤
      2 * advSPDOW F qH (pdRed F qG qH qD A) +
        2 * (3 * (qD : ℝ) * qG + (qD : ℝ) ^ 2 + 4 * qD + qG) / Fintype.card R +
        4 * (qD : ℝ) / Fintype.card Z := by
  sorry

end CityOAEP
