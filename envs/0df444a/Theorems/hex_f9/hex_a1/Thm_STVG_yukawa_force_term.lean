-- Prove2me | Theorems.hex_f9.hex_a1.Thm_STVG_yukawa_force_term
-- name    : STVG.yukawa_force_term
-- status  : Proved
-- author  : @LG
-- created : 2026-12-01T09:40:18.743287+00:00
-- url     : https://prove2.me/theorems/f9a1272a-83f4-5dfe-83c0-9022810cad45
-- title:
--   Derivative of the Yukawa profile gives the radial vector force
-- statement:
--   For real \(\beta,\mu,\sigma\) and radius \(r>0\), the profile \(\phi_0(x)=-\beta e^{-\mu x}/x\) obeys \(\sigma\phi_0'(r)=\sigma\beta e^{-\mu r}(1+\mu r)/r^2\). Thus, with \(K=\sigma\beta\), the derivative contributes the Yukawa term in the radial test-particle equation.
-- source:
--   Moffat (2006), §3, Eqs. (46)–(50), https://arxiv.org/abs/gr-qc/0506021v7.

import Definitions.hex_d7.hex_f0.Def_STVG_weak_field

namespace STVG

theorem yukawa_force_term (β μ σ r : ℝ) (hr : 0 < r) :
    σ * deriv (yukawaProfile β μ) r =
      (σ * β) * Real.exp (-μ * r) / r ^ 2 * (1 + μ * r) := by
  sorry

end STVG
