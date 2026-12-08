-- Prove2me | Theorems.hex_e5.hex_4c.Thm_CityNTRU_ntru_rlwe_secure
-- name    : CityNTRU.ntru_rlwe_secure
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:04.168148+00:00
-- url     : https://prove2.me/theorems/e54c490f-1a05-5e78-854d-c5b7d4eafeec
-- title:
--   IND-CPA security of NTRU-type encryption from decisional NTRU and Ring-LWE
-- statement:
--   Let $R$ be a finite commutative ring and $p\in R$ a unit. A key sampler $K$ maps uniform coins to a unit $f\in R^\times$ and an element $g\in R$; an error sampler $\chi$ maps uniform coins to $R$; $\mathrm{emb}:M\to R$ embeds messages. The scheme has public key $h=p\,g/f$ and ciphertext $h\,s+p\,e+\mathrm{emb}(m)$ with $s,e\leftarrow\chi$. Adversaries are arbitrary functions of finite uniform coins. $\mathrm{Adv}^{\mathrm{cpa}}(A)=|2\Pr[b'=b]-1|$, where $A$ sees $h$, picks $(m_0,m_1)$ and sees the encryption of $m_b$; $\mathrm{Adv}^{\mathrm{ntru}}(D)=|\Pr[D(g/f)=1]-\Pr[D(u)=1]|$ with $u$ uniform in $R$; $\mathrm{Adv}^{\mathrm{rlwe}}(D)=|\Pr[D(a,as+e)=1]-\Pr[D(a,u)=1]|$ with $a,u$ uniform in $R$ and $s,e\leftarrow\chi$ (one sample, normal form). The reduction $\mathsf{ntruRed}(A)$, on input $h_0$, samples $b,s,e$, runs $A$ on the public key $p\,h_0$ and the ciphertext $p\,h_0\,s+p\,e+\mathrm{emb}(m_b)$ and outputs $[b'=b]$; $\mathsf{rlweRed}(A)$, on input $(a,y)$, samples $b$, runs $A$ on the public key $p\,a$ and the ciphertext $p\,y+\mathrm{emb}(m_b)$ and outputs $[b'=b]$. Then for every $K$, $\chi$, $\mathrm{emb}$ and $A$, $$\mathrm{Adv}^{\mathrm{cpa}}(A)\le2\,\mathrm{Adv}^{\mathrm{ntru}}(\mathsf{ntruRed}(A))+2\,\mathrm{Adv}^{\mathrm{rlwe}}(\mathsf{rlweRed}(A)).$$ The bound is false when $p$ is not a unit.
-- source:
--   cf. D. Stehlé, R. Steinfeld, Making NTRU as secure as worst-case problems over ideal lattices, EUROCRYPT 2011, https://eprint.iacr.org/2013/004 — the IND-CPA proof, in computational form over an abstract finite commutative ring: the paper replaces the decisional-NTRU step by a statistical closeness theorem, works over $x^n+1$, and takes $a$ and the public-key target uniform over units (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_d6.hex_3c.Def_CityNTRU

namespace CityNTRU

/-- **IND-CPA security from decisional NTRU and Ring-LWE (cf. SS11,
computational form over an abstract ring).** Let `R` be a finite commutative ring and `p` a unit of `R`. For every
key sampler `K`, error sampler `χ`, message embedding `emb` and IND-CPA adversary `A` against
`pk = p·g/f`, `ct = pk·s + p·e + emb(m)`,
`Adv^cpa(A) ≤ 2·Adv^ntru(ntruRed A) + 2·Adv^rlwe(rlweRed A)`,
with the fixed reductions `ntruRed` and `rlweRed`. -/
theorem ntru_rlwe_secure {R : Type} [CommRing R] [Fintype R] {M : Type}
    (p : R) (hp : IsUnit p) (emb : M → R) (K : KeySampler R) (χ : Sampler R)
    (A : CPAAdv R M) :
    advCPA p emb K χ A ≤
      2 * advNTRU K (ntruRed p emb χ A) + 2 * advRLWE χ (rlweRed p emb A) := by
  sorry

end CityNTRU
