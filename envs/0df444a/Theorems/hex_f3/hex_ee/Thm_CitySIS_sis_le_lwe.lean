-- Prove2me | Theorems.hex_f3.hex_ee.Thm_CitySIS_sis_le_lwe
-- name    : CitySIS.sis_le_lwe
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:48.304268+00:00
-- url     : https://prove2.me/theorems/f3ee19f4-9e8d-534b-acc8-3d64833d2409
-- title:
--   An SIS solver distinguishes LWE
-- statement:
--   Let $q$ be prime, $A$ uniform in $\mathbb{Z}_q^{n\times\iota}$ with $m = |\iota|$, $\beta < q$, and let $\chi$ be an error distribution on $\mathbb{Z}_q$ (the image of a uniform element of a finite nonempty set) all of whose values have centred representative of absolute value at most $B$. Put $T = m\beta B$. For an $\mathrm{SIS}_\beta$ solver $S$, the distinguisher $\mathsf{lweRed}(S)$ on input $(A, b)$ computes $z = S(\omega, A)$ and accepts iff $z$ is an $\mathrm{SIS}_\beta$ solution for $A$ and the centred representative of $\langle z, b\rangle \bmod q$ has absolute value at most $T$. Then $$\mathsf{Adv}^{\mathrm{sis}}_\beta(S) \le \mathsf{Adv}^{\mathrm{lwe}}_\chi(\mathsf{lweRed}(S)) + \frac{2T+1}{q},$$ where $\mathsf{Adv}^{\mathrm{lwe}}_\chi(D) = \lvert\Pr[D(A, s^{\mathsf T}A + e) = 1] - \Pr[D(A, b) = 1]\rvert$ for uniform $s$, uniform $b$ and independent errors $e_j \sim \chi$. The constants are those of this formalization.
-- source:
--   D. Micciancio, O. Regev, Lattice-based cryptography, in Post-Quantum Cryptography, Springer 2009, https://doi.org/10.1007/978-3-540-88702-7_5; O. Regev, On lattices, learning with errors, random linear codes, and cryptography, J. ACM 2009, https://doi.org/10.1145/1568318.1568324 (the short-dual-vector distinguisher; constants ours) (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_cc.hex_05.Def_CitySIS

namespace CitySIS

/-- **An SIS solver distinguishes LWE** (Micciancio–Regev 2009). Let `q` be prime,
`β < q`, and let every error `χ(e)` have centred representative of absolute value at most `B`.
With `T = |ι| · β · B`, for every `SIS_β` solver `S` the fixed distinguisher `lweRed β T S`
(accept iff `z` is a solution and `|⟨z, b⟩ mod q| ≤ T`) satisfies
`Adv_SIS_β(S) ≤ Adv_LWE(lweRed β T S) + (2 T + 1) / q`. -/
theorem sis_le_lwe {q n : ℕ} [NeZero q] [Fact q.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : Type} [Fintype E] [Nonempty E] (χ : E → ZMod q) (β B : ℕ) (hβ : β < q)
    (hχ : ∀ e, (χ e).valMinAbs.natAbs ≤ B) (S : SISAdv q n ι) :
    advSIS β S ≤ advLWE χ (lweRed β (Fintype.card ι * β * B) S) +
      (2 * ((Fintype.card ι * β * B : ℕ) : ℝ) + 1) / q := by
  sorry

end CitySIS
