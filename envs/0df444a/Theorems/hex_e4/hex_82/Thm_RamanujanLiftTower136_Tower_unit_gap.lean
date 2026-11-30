-- Prove2me | Theorems.hex_e4.hex_82.Thm_RamanujanLiftTower136_Tower_unit_gap
-- name    : RamanujanLiftTower136.Tower.unit_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:19:14.321672+00:00
-- url     : https://prove2.me/theorems/e482b1d3-1ab8-5a7e-959c-6012619ce934
-- title:
--   No unit of $\mathbb{Q}(\sqrt{17})$ strictly between $1$ and $\varepsilon_0=4+\sqrt{17}$
-- statement:
--   Let $F=\mathbb{Q}(\sqrt{17})$ and $\varepsilon_0=4+\sqrt{17}$. Elements of the ring of integers $\mathcal O_F$ are $w=(a+b\sqrt{17})/2$ with $a,b\in\mathbb{Z}$ of the same parity, and $w$ is a unit iff $N_{F/\mathbb{Q}}(w)=(a^2-17b^2)/4=\pm1$. The claim is that no unit satisfies
--
--   $$
--   1<w<\varepsilon_0
--   $$
--
--   in the real embedding $\sqrt{17}>0$. Equivalently: if $a\equiv b \pmod 2$ and $a^2-17b^2=\pm4$, then $(a+b\sqrt{17})/2\notin(1,4+\sqrt{17})$.
--
--   Consequently every unit positive at the first embedding is a power of $\varepsilon_0$, the fundamental unit; since $N(\varepsilon_0)=-1$, the totally positive units are exactly the even powers $\varepsilon_0^{2k}$ and hence are squares.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 3, proof of Proposition 3.3 (Arithmetic base data), following [KV26a, Lemma 7.1]: 'Suppose a unit w has first real embedding satisfying 1<w<ε0 ... Thus b = 1 ... a^2 = 13 or 21, impossible.'

import Mathlib

theorem RamanujanLiftTower136.Tower.unit_gap (a b : ℤ) (hpar : a ≡ b [ZMOD 2])
    (hn : a ^ 2 - 17 * b ^ 2 = 4 ∨ a ^ 2 - 17 * b ^ 2 = -4)
    (h1 : 1 < ((a : ℝ) + b * Real.sqrt 17) / 2)
    (h2 : ((a : ℝ) + b * Real.sqrt 17) / 2 < 4 + Real.sqrt 17) : False := by sorry
