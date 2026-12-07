-- Prove2me | Theorems.hex_db.hex_fe.Thm_CityFO_react
-- name    : CityFO.react
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:59.164884+00:00
-- url     : https://prove2.me/theorems/dbfe1ddb-8f40-5fd1-8a28-cc38e78a277b
-- title:
--   REACT is IND-CCA
-- statement:
--   For every asymmetric scheme $E$, deterministic symmetric scheme $S$ and IND-CCA adversary $A$ against REACT making at most $q_G$, $q_H$, $q_D$ queries to $G$, $H$ and decryption, the fixed reduction $\mathsf{redOW}_S(A)$ makes at most $q_G+2q_H$ plaintext-checking queries and no others, and $$\mathrm{Adv}^{\mathrm{ind\text{-}cca}}_{\mathrm{REACT}}(A)\le2\,\mathrm{Adv}^{\mathrm{ow\text{-}pca}}_E(\mathsf{redOW}_S(A))+\mathrm{Adv}^{\mathrm{ot}}_S(\mathsf{redSE}_{E,S}(A))+\frac{2q_D}{|T_g|}+2\,\varepsilon_E.$$
-- source:
--   T. Okamoto, D. Pointcheval, REACT: Rapid Enhanced-security Asymmetric Cryptosystem Transform, CT-RSA 2001, https://doi.org/10.1007/3-540-45353-9_13 (main theorem; constants our own conservative accounting, with an added decryption-failure term since OP01 assumes perfect correctness)

import Mathlib
import Definitions.hex_be.hex_b4.Def_CityFO

namespace CityFO

/-- **REACT is IND-CCA (Okamoto–Pointcheval, CT-RSA 2001).** For every asymmetric scheme `E`,
deterministic symmetric scheme `S` and IND-CCA adversary making at most `q_G`, `q_H`, `q_D`
queries to `G`, `H` and decryption, the fixed reduction `redOW S A` makes at most
`q_G + 2 q_H` plaintext-checking queries (and no others), and
`Adv^{ind-cca}_{REACT}(A) ≤ 2·Adv^{ow-pca}_E(redOW S A) + Adv^{ot}_S(redSE E S A)
  + 2 q_D/|Tg| + 2 ε_E`, where `ε_E` is the average decryption failure of `E`. -/
theorem react {KC RC PK SK Rs C1 Ks M C2 Tg : Type} [Fintype KC] [Nonempty KC] [Fintype RC]
    [Nonempty RC] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs] [Fintype Ks] [Nonempty Ks]
    [Fintype M] [DecidableEq M] [Nonempty M] [Fintype C1] [DecidableEq C1] [Fintype C2]
    [DecidableEq C2] [Fintype Tg] [DecidableEq Tg] [Nonempty Tg]
    (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2) (qG qH qD : ℕ)
    (A : OAdv PK (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool)
    (hG : A.Bounded rIsG qG) (hH : A.Bounded rIsH qH) (hD : A.Bounded rIsD qD) :
    (redOW S A).Bounded owIsG 0 ∧ (redOW S A).Bounded owIsP (qG + 2 * qH) ∧
      (redOW S A).Bounded owIsV 0 ∧
      advREACT E S A ≤
        2 * advOW (const0 E) (redOW S A) + advOT S (redSE E S A) +
          2 * (qD : ℝ) / Fintype.card Tg + 2 * failAvg (const0 E) := by sorry
end CityFO
