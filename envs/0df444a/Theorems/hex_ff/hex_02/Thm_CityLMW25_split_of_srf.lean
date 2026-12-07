-- Prove2me | Theorems.hex_ff.hex_02.Thm_CityLMW25_split_of_srf
-- name    : CityLMW25.split_of_srf
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T19:48:15.31394+00:00
-- url     : https://prove2.me/theorems/ff025400-d977-5873-8959-8c04766da693
-- title:
--   Splitting the key of an SRF-DEPIR
-- statement:
--   Let $S$ be a two-round passive-server SK-DEPIR in the secret random function model $R:D\to\{0,1\}$ whose key generation, preprocessing and queries make at most $t_K,t_P,t_Q$ calls to $R$. For every $m\in\mathbb N$ there is a split-key scheme $T$ with the same $N,M,\ell$ such that
--   1. if $S$ is $\varepsilon$-correct, then $T$ is $\bigl(\varepsilon+\tfrac{2t_Qt_P}{m+1}\bigr)$-correct;
--   2. for every $B_q$ and $\delta$, if $S$ is $B_q$-query $\delta$-secure, then so is $T$;
--   3. $|K_q^T|\le|K^S|\,(2|D|+1)^{t_K+Nmt_Q}$.
--
--   **Formalization Note** The query key stores $R$ on the points queried by key generation as well as by $m$ emulated queries per index (LMW25 stores only the latter); this is what makes security carry over exactly.
-- source:
--   W.-K. Lin, E. Mook, D. Wichs, Black Box Crypto is Useless for Doubly Efficient PIR, https://eprint.iacr.org/2025/552 (Def 5.4, Lemmas 4.5, 5.5, 5.6, 5.8, 5.10, Thm 5.1, Cor 5.2); R. Canetti, J. Holmgren, S. Richelson, Towards Doubly Efficient Private Information Retrieval, TCC 2017, https://eprint.iacr.org/2017/568 (§4.4, Claim 4, Thms 2–3)

import Definitions.hex_cd.hex_fe.Def_CityLMW25

namespace CityLMW25

/-- **Splitting the key of an SRF-DEPIR (LMW25 Lemma 5.5), concrete form.** Let `S` be a
two-round passive-server SK-DEPIR in the secret random function model (`R : D → Bool`) whose
key generation, preprocessing and queries make at most `tK`, `tP`, `tQ` calls to `R`. For every
`m` there is a split-key scheme with the same `N`, `M`, `ℓ` such that
1. if `S` is `ε`-correct, it is `(ε + 2 tQ tP / (m + 1))`-correct;
2. if `S` is `Bq`-query `δ`-secure, so is it;
3. `|K_qry| ≤ |K| · (2|D| + 1)^(tK + N m tQ)`. -/
theorem split_of_srf {N M ℓ : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (S : OScheme N M ℓ D Bool) {tK tP tQ : ℕ} (hq : S.QBounds tK tP tQ) (m : ℕ) :
    ∃ T : SplitScheme N M ℓ,
      (∀ ε : ℝ, S.Correct (srfOracle D) ε →
        T.Correct (ε + 2 * (tQ : ℝ) * tP / (m + 1))) ∧
      (∀ (Bq : ℕ) (δ : ℝ), S.Secure (srfOracle D) Bq δ → T.SKSecure Bq δ) ∧
      Fintype.card T.Kq ≤ Fintype.card S.K * (2 * Fintype.card D + 1) ^ (tK + N * m * tQ) := by
  sorry

end CityLMW25
