-- Prove2me | Theorems.hex_ef.hex_df.Thm_CityRegev_dual_cpa
-- name    : CityRegev.dual_cpa
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:16.117621+00:00
-- url     : https://prove2.me/theorems/efdf4111-35ba-5ddd-900b-7324944fbbc8
-- title:
--   IND-CPA security of dual Regev encryption from decision LWE
-- statement:
--   Let $q\ge1$, $n,m\ge0$, $\chi$ a sampler on $\mathbb{Z}_q$. For every adversary $\mathcal{A}$ against dual Regev encryption with parameters $(n,m,\chi)$ and uniform binary secret keys, $$\mathrm{Adv}^{\mathrm{cpa}}(\mathcal{A})\le 2\,\mathrm{Adv}^{\mathrm{lwe}}_{n,m+1,\mathrm{unif},\chi}(\mathtt{dualRed}\ \mathcal{A})+\sqrt{q^{n}/2^m},$$ where the LWE instance has dimension $n$, $m+1$ samples, uniform secret and errors from $\chi$, and `dualRed` $\mathcal{A}$ is the fixed distinguisher of the definitions file: the first $m$ rows of its challenge matrix are $A$, the last row is $u$, and the challenge vector with $\mu\lfloor q/2\rfloor$ added to its last entry is the ciphertext, for a random bit $\mu$; it outputs whether $\mathcal{A}$ guessed $\mu$.
--
--   **Formalization Note.** The secret key is a uniform binary vector, not a discrete Gaussian.
-- source:
--   cf. C. Gentry, C. Peikert, V. Vaikuntanathan, Trapdoors for hard lattices and new cryptographic constructions, STOC 2008, https://eprint.iacr.org/2007/432 (dual cryptosystem; here with binary secret keys) (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_39.hex_38.Def_CityRegev

namespace CityRegev

open Matrix

/-- IND-CPA security of dual Regev encryption (cf. Gentry–Peikert–Vaikuntanathan 2008;
binary secret keys): for every adversary `A`,
`Adv^cpa(A) ≤ 2·Adv^lwe_{n,m+1,χ}(dualRed A) + √(q^n / 2^m)`, where `dualRed A` is the fixed
reduction of the definitions file. -/
theorem dual_cpa {q : ℕ} [NeZero q] (n m : ℕ) (χ : Samp q)
    (A : CPAAdv (DualPK q n m) (CTk q m)) :
    advCPA (dualRegev n m χ) A ≤
      2 * advLWE (Samp.unif q) χ (dualRed A) + Real.sqrt ((q : ℝ) ^ n / 2 ^ m) := by sorry

end CityRegev
