-- Prove2me | Theorems.hex_ea.hex_16.Thm_CityLWEForms_normal_form
-- name    : CityLWEForms.normal_form
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:50.197227+00:00
-- url     : https://prove2.me/theorems/ea16d514-f5b8-56ce-a4ef-bed164be43e1
-- title:
--   Normal-form LWE: secret drawn from the error distribution (exact reduction)
-- statement:
--   Throughout, $q\ge1$ is a modulus, an **instance** is a pair $(A,b)\in\mathbb Z_q^{m\times n}\times\mathbb Z_q^m$, a distribution is the image of uniform coins from a nonempty finite set, and $\mathrm{Adv}^{\mathrm{lwe}}_{m,\sigma,\chi}(D)$ is the absolute difference between the acceptance probabilities of a distinguisher $D$ (an arbitrary function of finite uniform coins and an instance) on $(A,As+e)$, with $A$ uniform, $s\leftarrow\sigma$, $e\leftarrow\chi^m$, and on a uniform pair $(A,u)$.
--
--   Let $D$ be a distinguisher for $m$-sample instances in dimension $n$. The **normal-form reduction** $\mathsf{nfRed}\,D$ takes an instance $(A,b)$ with $n+m$ samples, splits it into the first $n$ samples $(A_1,b_1)$ and the last $m$ samples $(A_2,b_2)$, and, if $\det A_1$ is a unit of $\mathbb Z_q$, runs $D$ on
--
--   $$
--   (\bar A,\ b_2+\bar A b_1),\qquad \bar A=-A_2A_1^{-1};
--   $$
--
--   otherwise it outputs $0$. Let $\mathsf{pInv}(q,n)$ be the probability that a uniform $n\times n$ matrix over $\mathbb Z_q$ is invertible. Then for every secret distribution $\sigma$ on $\mathbb Z_q^n$, every error distribution $\chi$ on $\mathbb Z_q$ and every $D$,
--
--   $$
--   \mathrm{Adv}^{\mathrm{lwe}}_{n+m,\sigma,\chi}(\mathsf{nfRed}\,D)=\mathsf{pInv}(q,n)\cdot\mathrm{Adv}^{\mathrm{lwe}}_{m,\chi^{n},\chi}(D),
--   $$
--
--   where on the right-hand side the secret consists of $n$ independent draws from $\chi$.
--
--   So LWE whose secret is drawn from the error distribution is as hard as LWE with an arbitrary secret distribution, at the cost of $n$ samples and the factor $\mathsf{pInv}(q,n)$.
--
--   **Formalization Note** $q$ is any modulus with `[NeZero q]`, not necessarily prime; invertibility is `IsUnit A₁.det`, and $A_1^{-1}$ is Mathlib's matrix inverse.
-- source:
--   cf. B. Applebaum, D. Cash, C. Peikert, A. Sahai, Fast cryptographic primitives and circular-secure encryption based on hard learning problems, CRYPTO 2009, https://doi.org/10.1007/978-3-642-03356-8_35 — the transformation of LWE to its normal form (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_78.hex_c8.Def_CityLWEForms

open Matrix

namespace CityLWEForms

/-- Normal form (cf. ACPS09), exact version. For every secret distribution `σ` and
error distribution `χ`, the fixed reduction `nfRed` turns a distinguisher `D` for `m`-sample
LWE with secret drawn from `χ^n` into a distinguisher for `(n + m)`-sample LWE with secret
drawn from `σ`, and its advantage is that of `D` times the probability that a uniform
`n × n` matrix over `Z_q` is invertible. -/
theorem normal_form {q n m : ℕ} [NeZero q] {C : Type} [Fintype C]
    (σ : Dist (Fin n → ZMod q)) (χ : Dist (ZMod q)) (D : C → Inst q n m → Bool) :
    advLWE σ χ (nfRed D) = pInv q n * advLWE (χ.pow n) χ D := by sorry

end CityLWEForms
