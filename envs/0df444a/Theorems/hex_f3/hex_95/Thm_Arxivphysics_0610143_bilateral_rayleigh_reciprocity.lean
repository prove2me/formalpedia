-- Prove2me | Theorems.hex_f3.hex_95.Thm_Arxivphysics_0610143_bilateral_rayleigh_reciprocity
-- name    : Arxivphysics_0610143.bilateral_rayleigh_reciprocity
-- status  : Proved
-- author  : @fl-39
-- created : 2026-12-01T21:41:15.562161+00:00
-- url     : https://prove2.me/theorems/f3955035-4691-5cb9-a5c1-5e3968921ece
-- title:
--   Bilateral Rayleigh-expansion reciprocity identity for periodic gratings
-- statement:
--   Let $d > 0$, $k > 0$, $h \in \mathbb{R}$, and $|\alpha| < k$, and let $(\varepsilon, \mu)$ be a linear, local, symmetric ($\varepsilon^\top = \varepsilon$, $\mu^\top = \mu$), $y$-decoupled, $d$-periodic grating medium supported in the slab $|z| \le h$ with vacuum outside ($|z| > h$). Let $u_1, u_2 \in H^1_{\mathrm{loc}}(\mathbb{R}^2)$ be weak solutions of the scalar periodic-grating wave equation
--   $$\nabla \cdot (A \nabla u) + k^2 s u = 0, \qquad A = J^\top \varepsilon_{xz}^{-1} J, \quad s = \mu_{yy},$$
--   such that $u_1$ is $\alpha$-quasi-periodic ($u_1(x+d,z) = e^{i\alpha d} u_1(x,z)$) and $u_2$ is $(-\alpha)$-quasi-periodic ($u_2(x+d,z) = e^{-i\alpha d} u_2(x,z)$). Suppose that in the upper and lower vacuum half-spaces $z > h$ and $z < -h$ the fields admit bilateral Rayleigh expansions with incident zeroth-order amplitudes $c_j^+, c_j^- \in \mathbb{C}$ and outgoing harmonic amplitudes $a_j^+, a_j^- : \mathbb{Z} \to \mathbb{C}$ ($j = 1, 2$):
--   $$u_1(x, z) = c_1^+ e^{i(\alpha x - \beta_0 z)} + \sum_{m \in \mathbb{Z}} a_1^+(m) e^{i(k_{x,m} x + \beta_m z)} \quad (z > h),$$
--   $$u_1(x, z) = c_1^- e^{i(\alpha x + \beta_0 z)} + \sum_{m \in \mathbb{Z}} a_1^-(m) e^{i(k_{x,m} x - \beta_m z)} \quad (z < -h),$$
--   and analogously for $u_2$ with tangential wavenumber $-\alpha$. Then the zeroth-order scattering amplitudes satisfy the bilinear reciprocity identity
--   $$c_1^+ a_2^+(0) + c_1^- a_2^-(0) = c_2^+ a_1^+(0) + c_2^- a_1^-(0).$$
--   This unifies both opposite-side transmission reciprocity ($c_1^+ = c_2^- = 1$, $c_1^- = c_2^+ = 0 \implies t_1(0) = t_2(0)$) and same-side reflection reciprocity ($c_1^+ = c_2^+ = 1$, $c_1^- = c_2^- = 0 \implies r_1(0) = r_2(0)$).
-- source:
--   M. Iwanaga, A. S. Vengurlekar, T. Hatano, T. Ishihara, Reciprocal transmittances and reflectances: An elementary proof, arXiv:physics/0610143v4, Sec. II Eq. (1) and Sec. III Eqs. (4), (5c), (7) and reflection paragraph, PDF pp. 1-3

import Mathlib
import Definitions.hex_fb.hex_e9.Def_Arxivphysics_0610143_Basic

open MeasureTheory Matrix

namespace Arxivphysics_0610143

theorem bilateral_rayleigh_reciprocity (d k h α : ℝ) (hd : 0 < d) (hk : 0 < k) (hα : |α| < k)
    (ε μ : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℂ) (hm : IsReciprocalGratingMedium d h ε μ)
    (u₁ u₂ : ℝ × ℝ → ℂ) (c₁p c₁m c₂p c₂m : ℂ) (a₁p a₁m a₂p a₂m : ℤ → ℂ)
    (hw₁ : IsWeakSolution (tmCoeff ε) (tmPot μ) k u₁)
    (hq₁ : IsQuasiPeriodic d α u₁)
    (hup₁ : ∀ x z : ℝ, h < z →
      HasSum (fun m : ℤ => a₁p m * upMode d k α m (x, z))
        (u₁ (x, z) - c₁p * downMode d k α 0 (x, z)))
    (hdn₁ : ∀ x z : ℝ, z < -h →
      HasSum (fun m : ℤ => a₁m m * downMode d k α m (x, z))
        (u₁ (x, z) - c₁m * upMode d k α 0 (x, z)))
    (hw₂ : IsWeakSolution (tmCoeff ε) (tmPot μ) k u₂)
    (hq₂ : IsQuasiPeriodic d (-α) u₂)
    (hup₂ : ∀ x z : ℝ, h < z →
      HasSum (fun m : ℤ => a₂p m * upMode d k (-α) m (x, z))
        (u₂ (x, z) - c₂p * downMode d k (-α) 0 (x, z)))
    (hdn₂ : ∀ x z : ℝ, z < -h →
      HasSum (fun m : ℤ => a₂m m * downMode d k (-α) m (x, z))
        (u₂ (x, z) - c₂m * upMode d k (-α) 0 (x, z))) :
    c₁p * a₂p 0 + c₁m * a₂m 0 = c₂p * a₁p 0 + c₂m * a₁m 0 := by sorry

end Arxivphysics_0610143
