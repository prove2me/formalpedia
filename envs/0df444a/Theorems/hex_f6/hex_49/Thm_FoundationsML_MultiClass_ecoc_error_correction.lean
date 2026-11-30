-- Prove2me | Theorems.hex_f6.hex_49.Thm_FoundationsML_MultiClass_ecoc_error_correction
-- name    : FoundationsML.MultiClass.ecoc_error_correction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:03:27.48305+00:00
-- url     : https://prove2.me/theorems/f64970e2-386d-5e68-955e-258ed9cb20dc
-- title:
--   ECOC corrects up to $\lfloor (d-1)/2\rfloor$ binary errors
-- statement:
--   This is the error-correction guarantee of error-correcting output codes (ECOC) from Section 9.4.3.
--
--   Let $M$ be a $k\times c$ code matrix whose $l$-th row $M_l$ is the code word of class $l\in[k]$. Let $d\ge1$ be a lower bound on the Hamming distance between the code words of any two distinct classes:
--   $$
--   d_H(M_l,M_{l'})\ge d\qquad(l\ne l').
--   $$
--   Let $v=(h_1(x),\dots,h_c(x))$ be the vector of binary predictions at a point $x$ whose true class is $l$, and suppose that at most $r_0=\lfloor (d-1)/2\rfloor$ of these predictions are wrong, i.e. $d_H(M_l,v)\le\lfloor (d-1)/2\rfloor$. Then:
--
--   1. the code word of the true class is strictly closest to $v$: $d_H(M_l,v)<d_H(M_{l'},v)$ for every $l'\ne l$;
--   2. consequently, every minimizer of $l'\mapsto d_H(M_{l'},v)$ equals $l$, so the ECOC classifier (9.18), $h(x)=\operatorname{argmin}_{l'}d_H(M_{l'},h(x))$, predicts the correct class.
--
--   This makes precise the claim that up to $r_0=\lfloor (d-1)/2\rfloor$ binary classification errors are corrected by ECOC decoding.
--
--   **Formalization Note** Code entries and predictions are integers, so the statement covers binary codes in $\{-1,+1\}$ and also ternary codes; $\lfloor (d-1)/2\rfloor$ is computed with natural-number division. The hypothesis $d\ge1$ says that the code words are pairwise distinct.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.4.3 (Error-correcting output codes), eq. (9.18) and the following paragraph, p. 231

import Mathlib

namespace FoundationsML.MultiClass

theorem ecoc_error_correction {k c : ℕ} (M : Fin k → Fin c → ℤ) (d : ℕ) (hd1 : 1 ≤ d)
    (hd : ∀ l l' : Fin k, l ≠ l' → d ≤ hammingDist (M l) (M l'))
    (l : Fin k) (v : Fin c → ℤ) (hr : hammingDist (M l) v ≤ (d - 1) / 2) :
    (∀ l' : Fin k, l' ≠ l → hammingDist (M l) v < hammingDist (M l') v) ∧
    (∀ l' : Fin k, (∀ j : Fin k, hammingDist (M l') v ≤ hammingDist (M j) v) → l' = l) := by sorry

end FoundationsML.MultiClass
