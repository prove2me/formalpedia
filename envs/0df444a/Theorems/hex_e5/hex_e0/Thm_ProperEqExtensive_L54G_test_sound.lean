-- Prove2me | Theorems.hex_e5.hex_e0.Thm_ProperEqExtensive_L54G_test_sound
-- name    : ProperEqExtensive.L54G.test_sound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:23:28.663872+00:00
-- url     : https://prove2.me/theorems/e5e0c8a9-0b48-5b99-959e-51f14e4e9633
-- title:
--   The polymatrix test is sound: passing it makes the linearisation exact
-- statement:
--   Let $\Gamma$ be an extensive-form game. Write $c_\rho$ for the canonical pure strategy through the sequence $\rho$, which plays towards $\rho$ and plays the first action everywhere else. Let
--   $$D_i(x)=u_i(x)-\langle\tilde u_i(x),x_i\rangle$$
--   be the difference between player $i$'s utility and its reference-point linearisation. Suppose the test passes, that is, $\sum_{\vec\rho}D_i(c_{\vec\rho})^2=0$ for every player $i$. Then the linearisation is exact on the product of sequence-form polytopes:
--   $$\langle u_i(x),y\rangle=\langle\tilde u_i(x),y\rangle\qquad\text{for all }x\in\textstyle\prod_pX_p,\ y\in X_i.$$
--
--   The proof uses the fact that every point of a sequence-form polytope is an affine combination of the canonical pure strategies.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 5.4 and its proof, p. 14 (PDF p. 16); LP (4), p. 10 (PDF p. 12).

import Mathlib
import Definitions.hex_df.hex_a1.Def_ProperEqExtensive_L54G

namespace ProperEqExtensive.L54G

open ProperEqExtensive

theorem test_sound (Γ : EFG) (h : polyTest Γ = true) : LinExact Γ := by sorry

end ProperEqExtensive.L54G
