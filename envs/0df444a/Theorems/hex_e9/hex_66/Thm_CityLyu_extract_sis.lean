-- Prove2me | Theorems.hex_e9.hex_66.Thm_CityLyu_extract_sis
-- name    : CityLyu.extract_sis
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:45.613931+00:00
-- url     : https://prove2.me/theorems/e9667a7b-9d67-58ba-b177-04277e71cbb6
-- title:
--   Special soundness: two accepting transcripts give a short kernel vector
-- statement:
--   Let $S\in\mathbb{Z}^{m\times k}$ satisfy $\|Sc\|_\infty\le\beta$ for every challenge, $T=AS \bmod q$, and let $(w,c,z)$, $(w,c^\prime,z^\prime)$ be two accepting transcripts with the same commitment and challenges $c,c^\prime$ in the challenge space (so $Az=w+Tc$, $Az^\prime=w+Tc^\prime \pmod q$ and $\|z\|_\infty,\|z^\prime\|_\infty\le B-\beta$). Then $u=(z-z^\prime)-S(c-c^\prime)$ satisfies $Au=0 \pmod q$ and $\|u\|_\infty\le2B$, and $u$ is an SIS solution for $A$ with $\ell_\infty$ bound $2B$ (i.e. additionally $u\ne0$) if and only if $z-z^\prime\ne S(c-c^\prime)$. The SIS target is non-trivial only when $2B<q$.
-- source:
--   cf. V. Lyubashevsky, Lattice Signatures Without Trapdoors, EUROCRYPT 2012, https://eprint.iacr.org/2011/537 — the extraction step in the security proof of the signature scheme; V. Lyubashevsky, Fiat–Shamir with Aborts: Applications to Lattice and Factoring-Based Signatures, ASIACRYPT 2009, https://doi.org/10.1007/978-3-642-10366-7_35 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_89.hex_c4.Def_CityLyu

open Finset

/-- Special soundness, SIS form. Let `S` be any secret with `‖S c‖∞ ≤ β` for all challenges, and
let `(w, c, z)`, `(w, c', z')` be two accepting transcripts for the public key `T = A S` with the
same commitment. Then the extractor's output `u = (z - z') - S (c - c')` satisfies
`A u = 0 (mod q)` and `‖u‖∞ ≤ 2B`; so `u` is a solution of the SIS instance `A` with bound `2B`
exactly when it is nonzero, i.e. exactly when `z - z' ≠ S (c - c')`. -/
theorem CityLyu.extract_sis {n m k q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q))
    (S : Matrix (Fin m) (Fin k) ℤ) (κ B β : ℕ) (hS : CityLyu.Masks S κ (β : ℤ))
    (w : Fin n → ZMod q) (c c' : Fin k → ℤ) (z z' : Fin m → ℤ)
    (hc : c ∈ CityLyu.chal k κ) (hc' : c' ∈ CityLyu.chal k κ)
    (h : CityLyu.Verify A (CityLyu.pk A S) ((B : ℤ) - β) w c z)
    (h' : CityLyu.Verify A (CityLyu.pk A S) ((B : ℤ) - β) w c' z') :
    A.mulVec (CityLyu.red q (CityLyu.extract S c c' z z')) = 0 ∧
      CityLyu.InBox (2 * (B : ℤ)) (CityLyu.extract S c c' z z') ∧
      (CityLyu.IsSIS A (2 * (B : ℤ)) (CityLyu.extract S c c' z z') ↔
        z - z' ≠ S.mulVec (c - c')) := by sorry
