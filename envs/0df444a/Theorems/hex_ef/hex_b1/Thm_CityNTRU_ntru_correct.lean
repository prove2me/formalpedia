-- Prove2me | Theorems.hex_ef.hex_b1.Thm_CityNTRU_ntru_correct
-- name    : CityNTRU.ntru_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:03.305248+00:00
-- url     : https://prove2.me/theorems/efb1a838-58c5-570e-ba81-ca7622b29911
-- title:
--   NTRUEncrypt correctness under the coefficient bound $\|p\,r*g+f*m\|_\infty<q/2$
-- statement:
--   Setting: $N\ge1$; an element of $\mathbb{Z}[x]/(x^N-1)$ (or of $\mathbb{Z}_q[x]/(x^N-1)$) is its coefficient vector indexed by $\mathbb{Z}/N$, and $*$ is the cyclic convolution $(a*b)_k=\sum_i a_ib_{k-i}$ with unit $1$. $\|a\|_\infty=\max_i|a_i|$, $\|a\|_1=\sum_i|a_i|$. Reduction mod $q$ is coefficientwise and the centred lift takes each coefficient to its representative in $(-q/2,q/2]$. NTRUEncrypt with parameters $N,p,q\ge1$: the public key is $h=p\,f_q*g \bmod q$, a message $m$ is encrypted with blinding polynomial $r$ as $e=r*h+m \bmod q$, and decryption computes the centred lift $a$ of $f*e \bmod q$ and returns $f_p*a \bmod p$. Let $f,g,r,m$ be integer polynomials and $f_q$, $f_p$ polynomials over $\mathbb{Z}_q$, $\mathbb{Z}_p$ with $f_q*f\equiv1 \pmod q$ and $f_p*f\equiv1\pmod p$. If $$2\,\|p\,(r*g)+f*m\|_\infty<q,$$ then decrypting $e=r*h+m \bmod q$ returns $m \bmod p$. If moreover every coefficient of $m$ is its own centred representative mod $p$ (lies in $(-p/2,p/2]$), then the centred lift of the decryption is $m$ itself. No primality or coprimality of $p,q$ is assumed; invertibility of $f$ is given by the explicit inverses.
-- source:
--   cf. J. Hoffstein, J. Pipher, J. H. Silverman, NTRU: a ring-based public key cryptosystem, ANTS-III 1998 — the decryption criterion, in deterministic worst-case form (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_d6.hex_3c.Def_CityNTRU

namespace CityNTRU

/-- **NTRUEncrypt correctness (cf. HPS98).** Let `f, g, r, m ∈ ℤ[x]/(x^N - 1)`, let
`fq` and `fp` be inverses of `f` mod `q` and mod `p`, and `h = p·fq * g mod q`. If
`‖p·r*g + f*m‖_∞ < q/2`, then decrypting `e = r*h + m mod q` returns `m mod p`; if moreover
the coefficients of `m` are centred mod `p`, the centred lift of the decryption is `m`. -/
theorem ntru_correct (N p q : ℕ) [NeZero N] [NeZero p] [NeZero q]
    (f g r m : ZMod N → ℤ) (fq : ZMod N → ZMod q) (fp : ZMod N → ZMod p)
    (hfq : conv fq (red q f) = one) (hfp : conv fp (red p f) = one)
    (hsmall : 2 * normInf ((p : ℤ) • conv r g + conv f m) < q) :
    dec p q f fp (enc q (pubKey p q fq g) r m) = red p m ∧
    (lift (red p m) = m → lift (dec p q f fp (enc q (pubKey p q fq g) r m)) = m) := by
  sorry

end CityNTRU
