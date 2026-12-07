-- Prove2me | Theorems.hex_f8.hex_db.Thm_RoughSurfaceScattering_doubleLayer_jump_limits
-- name    : RoughSurfaceScattering.doubleLayer_jump_limits
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T23:42:08.727517+00:00
-- url     : https://prove2.me/theorems/f8db767b-333c-513c-a644-866a10b3a2ff
-- title:
--   Jump relations for the impedance double-layer potential on a rough interface
-- statement:
--   Let $f\in BC^{1,1}(\mathbb R)$, $k>0$, $0<\alpha<1$, $a<\inf f$, and $\varphi\in BC^{1,\alpha}(\Gamma)$. Let $\mathcal D\varphi(x)=\int_\Gamma\partial_{n'(y)}G_k^{+(I)}(x,y;a)\varphi(y)\,ds(y)$, with $n'$ the unit normal pointing into $D^+$. At each $x^*=(s,f(s))\in\Gamma$:
--   - the one-sided limits of $\mathcal D\varphi$ from $D^+$ and from $D^-$ exist, and their difference (upper minus lower) is $\varphi(s)$;
--   - the one-sided limits of $\partial_{n'(x^*)}\mathcal D\varphi$ exist and coincide.
--
--   *Proof sketch.*
--   1. Write $G=\Phi_k+(G-\Phi_k)$. The remainder is smooth near $\Gamma$, since $a<\inf f$ keeps the image points away, so it contributes continuously and with no jump.
--   2. For the $\Phi_k$ part, the classical jump relation of the double-layer potential on a $C^{1,\alpha}$ curve applies after localisation with a cutoff. The far part is smooth.
--   3. The continuity of the normal derivative (Lyapunov–Tauber) needs $\varphi\in C^{1,\alpha}$ (Colton–Kress Thm 3.2).
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4, eqs. (4.6)-(4.7) citing [42, Lemma 4.1] (S. N. Chandler-Wilde and B. Zhang / Zhang and Chandler-Wilde, integral equation methods for scattering by infinite rough surfaces, Math. Methods Appl. Sci. 2003); classical jump relations: D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thms. 3.1-3.2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem doubleLayer_jump_limits (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : a < finf f)
    (φ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (s : ℝ) :
    (∃ c d : ℂ,
      Tendsto (fun x => doubleLayer f k a 1 φ x) (𝓝[Dplus f] (gpt f s)) (𝓝 c) ∧
      Tendsto (fun x => doubleLayer f k a 1 φ x) (𝓝[Dminus f] (gpt f s)) (𝓝 d) ∧ c - d = φ s) ∧
    (∃ c : ℂ,
      Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x (normalUp f s))
        (𝓝[Dplus f] (gpt f s)) (𝓝 c) ∧
      Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x (normalUp f s))
        (𝓝[Dminus f] (gpt f s)) (𝓝 c)) := by
  sorry

end RoughSurfaceScattering
