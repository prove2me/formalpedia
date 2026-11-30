-- Prove2me | Theorems.hex_f0.hex_51.Thm_RamanujanLiftTower136_Tower_totally_definite
-- name    : RamanujanLiftTower136.Tower.totally_definite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:16:50.549985+00:00
-- url     : https://prove2.me/theorems/f051a288-136e-58e3-8a15-c29e04d31791
-- title:
--   (3.6): $D$ is totally definite; $\operatorname{nrd}(x)\gg0$ for $x\ne0$
-- statement:
--   This formalizes the statement after (3.6) that $D=(-1,-3)_F$ is totally definite. It is also the fact, used in the proof of Proposition 3.3, that the reduced norm of a nonzero quaternion is totally positive.
--
--   **Setting.** $F=\mathbb Q(\sqrt{17})$ has the two real embeddings $\tau_\pm(a+b\sqrt{17})=a\pm b\sqrt{17}$. For $x=x_0+x_1i+x_2j+x_3k\in D$,
--   $$\operatorname{nrd}(x)=x_0^2+x_1^2+3x_2^2+3x_3^2\in F .$$
--
--   **Statement.**
--
--   1. At each real embedding the reduced norm is the displayed diagonal quadratic form in the embedded coordinates:
--   $$\tau_\pm(\operatorname{nrd}x)=\tau_\pm(x_0)^2+\tau_\pm(x_1)^2+3\tau_\pm(x_2)^2+3\tau_\pm(x_3)^2 .$$
--
--   2. This form is positive definite at both embeddings. Consequently, for every $x\neq0$, $\operatorname{nrd}(x)$ is totally positive:
--   $$\tau_+(\operatorname{nrd}x)>0,\qquad \tau_-(\operatorname{nrd}x)>0 .$$
--
--   So $D$ is ramified at both real places, and the reduced norm of a unit of any order is a totally positive unit of $\mathcal O_F$.
--
--   **Formalization Note** `tauPlus`, `tauMinus`, `totallyPositive` and `nrd` are the platform definitions.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 3.4 after (3.6): 'At each real embedding, the displayed quadratic form is positive definite. This is the meaning of totally definite for D.'; Proposition 3.3 proof: 'Its reduced norm is a totally positive unit'.

import Definitions.hex_0d.hex_4f.Def_RamanujanLiftTower136_Tower_Arithmetic

namespace RamanujanLiftTower136.Tower
theorem totally_definite :
    (∀ x : D, tauPlus (nrd x) = tauPlus x.re ^ 2 + tauPlus x.imI ^ 2 +
      3 * tauPlus x.imJ ^ 2 + 3 * tauPlus x.imK ^ 2) ∧
    (∀ x : D, tauMinus (nrd x) = tauMinus x.re ^ 2 + tauMinus x.imI ^ 2 +
      3 * tauMinus x.imJ ^ 2 + 3 * tauMinus x.imK ^ 2) ∧
    (∀ x : D, x ≠ 0 → totallyPositive (nrd x)) := by sorry
end RamanujanLiftTower136.Tower
