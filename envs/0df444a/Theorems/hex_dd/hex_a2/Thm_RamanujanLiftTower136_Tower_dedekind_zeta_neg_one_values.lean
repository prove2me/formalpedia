-- Prove2me | Theorems.hex_dd.hex_a2.Thm_RamanujanLiftTower136_Tower_dedekind_zeta_neg_one_values
-- name    : RamanujanLiftTower136.Tower.dedekind_zeta_neg_one_values
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:11:08.088317+00:00
-- url     : https://prove2.me/theorems/dda2faf3-2e29-5f05-bee1-ce1b75b641a5
-- title:
--   $L(-1,\chi_{17})=-4$ and $\zeta_{\mathbb{Q}(\sqrt{17})}(-1)=1/3$
-- statement:
--   Let $\chi=\left(\frac{\cdot}{17}\right)$ be the quadratic character of conductor $17$ (the Kronecker character of $F=\mathbb{Q}(\sqrt{17})$), and let $L(s,\chi)$ be its Dirichlet $L$-function. Then
--
--   $$
--   \sum_{a=1}^{16}\chi(a)\,a^2 = 136,\qquad L(-1,\chi) = -\frac{17}{2}\sum_{a=1}^{16}\chi(a)\,B_2\!\left(\frac a{17}\right) = -4,
--   $$
--
--   and consequently, using $\zeta(-1)=-\tfrac1{12}$, the Dedekind zeta function of $F$ satisfies
--
--   $$
--   \zeta_F(-1)=\zeta(-1)\,L(-1,\chi)=\frac13 .
--   $$
--
--   These special values enter the mass computation for the definite quaternion algebra over $F$ ramified exactly at the two infinite places: the Eichler mass is a rational multiple of $\zeta_F(-1)$, and the value $1/3$ is what makes the level-one class number equal to one.
--
--   **Formalization Note** $L(s,\chi)$ is Mathlib's `ZMod.LFunction` of the function $a\mapsto\left(\frac{a}{17}\right)$ on $\mathbb{Z}/17\mathbb{Z}$; the product $\zeta(s)L(s,\chi)$ is stated directly rather than through a Dedekind zeta function of a number field, which Mathlib does not provide at negative integers.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 3, proof of Proposition 3.3: 'direct summation gives Σχ(a)a² = 136, so L(−1,χ) = −4 and ζ_F(−1) = ζ(−1)L(−1,χ) = 1/3'

import Mathlib
open Complex HurwitzZeta

theorem RamanujanLiftTower136.Tower.dedekind_zeta_neg_one_values :
    (∑ a ∈ Finset.range 17, jacobiSym a 17 * (a : ℤ) ^ 2) = 136 ∧
    ZMod.LFunction (fun a : ZMod 17 => ((jacobiSym a.val 17 : ℤ) : ℂ)) (-1) = -4 ∧
    riemannZeta (-1) * ZMod.LFunction (fun a : ZMod 17 => ((jacobiSym a.val 17 : ℤ) : ℂ)) (-1)
      = 1 / 3 := by sorry
