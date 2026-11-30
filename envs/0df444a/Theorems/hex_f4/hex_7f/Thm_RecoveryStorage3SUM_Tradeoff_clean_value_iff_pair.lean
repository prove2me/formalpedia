-- Prove2me | Theorems.hex_f4.hex_7f.Thm_RecoveryStorage3SUM_Tradeoff_clean_value_iff_pair
-- name    : RecoveryStorage3SUM.Tradeoff.clean_value_iff_pair
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:12:56.569371+00:00
-- url     : https://prove2.me/theorems/f47f0a7a-69ea-5c75-8d39-7f3e54b849e2
-- title:
--   Section 4.1: value-level and pair-level cleanness are equivalent for $C^\star=R+B$
-- statement:
--   Value-level and pair-level cleanness coincide, linking the definition of a clean run in Section 4.1, p.11, to its use in Claims 4.9 and 5.2, pp.13 and 16.
--
--   Let $A,B,R\subseteq\mathbb Z$ be finite with $R\subseteq A$, and let $C^\star=R+B=\{a+b: a\in R,\ b\in B\}$ be the marked set. For a modulus $p$ and a target $c$ the following are equivalent:
--
--   1. every marked value $c'\in C^\star$ with $c'\equiv c\pmod p$ satisfies $c'=c$ (the definition of a clean run);
--   2. every pair $(a,b)\in A\times B$ with $a+b\equiv c\pmod p$ and $a+b\in C^\star$ satisfies $a+b=c$ (the class of $r=c\bmod p$ contains no marked pair with sum other than $c$).
--
--   Lemma 4.4 bounds the probability of form 1, while Claims 4.9 and 5.2 use form 2. The equivalence holds because every marked value is itself the sum of a pair of $A\times B$, as $R\subseteq A$.
--
--   **Formalization Note** The sumset $R+B$ is written as the image of $R\times B$ under $(a,b)\mapsto a+b$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1 ('a run is clean for a target c if the residue class of c contains no marked value other than possibly c itself, that is, if every c' ∈ C* with c' ≡_p c satisfies c' = c'), p.11; Claim 4.9 proof, p.13; Claim 5.2 proof, p.16

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 4.1, p.11 (definition of a clean run: "every `c' ∈ C⋆` with `c' ≡_p c` satisfies
`c' = c`") versus its use in Claims 4.9 and 5.2 (the class of `r` contains no marked pair with sum
`≠ c`): for `C⋆ = R + B` with `R ⊆ A`, the value-level and pair-level forms of cleanness are
equivalent, since every marked value is the sum of a pair of `A × B`. -/
theorem clean_value_iff_pair (A B R : Finset ℤ) (hR : R ⊆ A) (p c : ℤ) :
    (∀ c' ∈ (R ×ˢ B).image (fun x => x.1 + x.2), c' % p = c % p → c' = c) ↔
      (∀ x ∈ A ×ˢ B, (x.1 + x.2) % p = c % p →
        x.1 + x.2 ∈ (R ×ˢ B).image (fun x => x.1 + x.2) → x.1 + x.2 = c) := by sorry

end RecoveryStorage3SUM.Tradeoff
