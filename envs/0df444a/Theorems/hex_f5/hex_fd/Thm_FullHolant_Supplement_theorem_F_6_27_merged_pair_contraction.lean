-- Prove2me | Theorems.hex_f5.hex_fd.Thm_FullHolant_Supplement_theorem_F_6_27_merged_pair_contraction
-- name    : FullHolant.Supplement.theorem_F_6_27_merged_pair_contraction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:51:02.686631+00:00
-- url     : https://prove2.me/theorems/f5fd89d0-e120-5fe0-8ffc-478de562f4f0
-- title:
--   Theorem F.6.27 (proof) — contracting one variable of $E_i$ against one of $E_j$ merges the two equality edges
-- statement:
--   Let $F:\{0,1\}^n\to\mathbb C$, and let $a,a',b,b'$ be four distinct variables such that $\{a,a'\}$ and $\{b,b'\}$ are equality constraints of $F$:
--   $$F(z)\ne0\ \Longrightarrow\ z_a=z_{a'}\ \text{and}\ z_b=z_{b'} .$$
--   For a phase $s$ consider the $(a,b)$ phase contraction (Equation (F.26)), written on full strings $x$ whose coordinates $a,b$ are overwritten:
--   $$c_s(x)=F(x_{a,b\leftarrow0})-s\,F(x_{a,b\leftarrow1}).$$
--   Then:
--
--   1. **(merged edge)** for every $s$ and every $x$,
--   $$c_s(x)=\begin{cases}u_s(x_{a'})\,F\bigl(x_{a,b\leftarrow x_{a'}}\bigr),& x_{a'}=x_{b'},\\0,& x_{a'}\ne x_{b'},\end{cases}\qquad u_s(0)=1,\ u_s(1)=-s;$$
--   2. **(all-zero coefficient)** $c_s(\mathbf 0)=F(\mathbf 0)$ for every $s$.
--
--   In the proof of Theorem F.6.27, $E_i=\{a,a'\}$ and $E_j=\{b,b'\}$ are edges of the perfect equality matching $W_f$, and $F=\tilde f$ is normalized by $\tilde f(\mathbf 0)=1$. Item 1 says that the contraction imposes $t_i=t_j$ on the common bits, that the partners $a',b'$ determine the deleted bits uniquely, and that the support lies in the coset obtained by merging $E_i$ and $E_j$. Item 2 shows that the contraction is nonzero.
--
--   **Formalization Note.** Bits are Booleans. Residual strings are represented by full strings with coordinates $a,b$ overwritten, so $c_s(x)$ does not depend on $x_a,x_b$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.27, Step 2 ('Contracting one variable from E_i and one from E_j imposes t_i = t_j, and the remaining partners determine the deleted bits uniquely. The contraction is nonzero since its all-zero coefficient is one. Its support is contained in the matching coset obtained by merging E_i, E_j.'), p.F-50 (PDF p.68); phase contraction (F.26), p.F-47 (PDF p.65); equality constraints (F.30), p.F-50.

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem theorem_F_6_27_merged_pair_contraction {n : ℕ} (F : (Fin n → Bool) → ℂ) (a a' b b' : Fin n)
    (haa' : a ≠ a') (hab : a ≠ b) (hab' : a ≠ b') (ha'b : a' ≠ b) (ha'b' : a' ≠ b')
    (hbb' : b ≠ b')
    (hE : ∀ z, F z ≠ 0 → z a = z a' ∧ z b = z b') :
    (∀ (s : ℂ) (x : Fin n → Bool),
      F (Function.update (Function.update x a false) b false) -
          s * F (Function.update (Function.update x a true) b true) =
        if x a' = x b' then
          (if x a' then -s else 1) * F (Function.update (Function.update x a (x a')) b (x a'))
        else 0) ∧
    (∀ s : ℂ,
      F (Function.update (Function.update (fun _ => false) a false) b false) -
          s * F (Function.update (Function.update (fun _ => false) a true) b true) =
        F (fun _ => false)) := by sorry

end FullHolant.Supplement
