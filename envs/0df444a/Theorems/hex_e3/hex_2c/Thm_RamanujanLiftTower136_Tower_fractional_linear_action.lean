-- Prove2me | Theorems.hex_e3.hex_2c.Thm_RamanujanLiftTower136_Tower_fractional_linear_action
-- name    : RamanujanLiftTower136.Tower.fractional_linear_action
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:56:49.071133+00:00
-- url     : https://prove2.me/theorems/e32c992f-161f-5ce1-bc5a-67e69d93cefd
-- title:
--   (3.12): $\varphi_g$ is a group action, translations are transitive, and $K_n$ is the stabilizer of $0$ mod $2^n$
-- statement:
--   This formalizes the properties of the fractional-linear action (3.12) used in Section 3.6 to identify $K/K_n$ with $\mathbb Z/2^n\mathbb Z$ (Lemma 3.4).
--
--   **Setting.** For a matrix $g=\begin{pmatrix}a&b\\c&e\end{pmatrix}$ over $\mathbb Q_2$ with $a,c,e\in\mathbb Z_2$, $b=2B$ with $B\in\mathbb Z_2$, and odd determinant $ae-bc$, put
--   $$\varphi_g(t)=\frac{at+b/2}{2ct+e},\qquad t\in\mathbb Z_2 .$$
--   This is the action $x\mapsto(ax+b)/(cx+e)$ written in the coordinate $x=2t$. The denominator is odd, so $\varphi_g$ maps $\mathbb Z_2$ to itself. This class contains every representative of $K=\ker(\mathrm{PGL}_2(\mathbb Z_2)\to\mathrm{PGL}_2(\mathbb F_2))$.
--
--   **Statement.**
--
--   1. **Transitivity.** The translation $\begin{pmatrix}1&2t\\0&1\end{pmatrix}$ sends $0$ to $t$.
--
--   2. **Action.** For two such matrices $g,h$,
--   $$\varphi_{hg}=\varphi_h\circ\varphi_g .$$
--
--   3. **Stabilizer of $0$.** For every $n$,
--   $$\varphi_g(0)\equiv0\pmod{2^n}\iff B\in2^n\mathbb Z_2\iff b\in2^{n+1}\mathbb Z_2 .$$
--   So $K_n$, defined by $b\in2^{n+1}\mathbb Z_2$, is exactly the stabilizer of $0$ modulo $2^n$. Hence $gK_n\mapsto\varphi_g(0)\bmod 2^n$ is the last bijection in (3.13).
--
--   **Formalization Note** `phi` is the platform's fractional-linear map. Hypotheses spell out the integrality pattern (upper-right entry $2B$) and the odd determinant; the paper's matrices in $K$ satisfy them.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 3.6, equation (3.12) and following: 'the usual fractional-linear action in the coordinate x = 2t becomes φ_g(t) = (at + b/2)/(2ct + e). The denominator is odd ... The translations (1 2t; 0 1) send 0 to t, proving transitivity. The condition that φ_g(0) = 0 (mod 2^n) is b ∈ 2^{n+1}Z2, exactly the condition defining K_n. Thus K_n is the stabilizer of 0'

import Definitions.hex_64.hex_61.Def_RamanujanLiftTower136_Tower_Construction

namespace RamanujanLiftTower136.Tower
theorem fractional_linear_action :
    (∀ t : ℤ_[2], phi !![1, 2 * (t : ℚ_[2]); 0, 1] 0 = t) ∧
    (∀ (g h : Matrix (Fin 2) (Fin 2) ℚ_[2]) (A B C E A' B' C' E' : ℤ_[2]),
      g 0 0 = A → g 0 1 = 2 * B → g 1 0 = C → g 1 1 = E → IsUnit (A * E - 2 * B * C) →
      h 0 0 = A' → h 0 1 = 2 * B' → h 1 0 = C' → h 1 1 = E' → IsUnit (A' * E' - 2 * B' * C') →
      ∀ t : ℤ_[2], phi (h * g) t = phi h (phi g t)) ∧
    (∀ (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) (A B C E : ℤ_[2]),
      g 0 0 = A → g 0 1 = 2 * B → g 1 0 = C → g 1 1 = E → IsUnit (A * E - 2 * B * C) →
      ∀ n : ℕ, ((2 : ℤ_[2]) ^ n ∣ phi g 0 ↔ (2 : ℤ_[2]) ^ n ∣ B)) := by sorry
end RamanujanLiftTower136.Tower
