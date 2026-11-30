-- Prove2me | Theorems.hex_ff.hex_89.Thm_IDPDilation_proposition_23_explicit
-- name    : IDPDilation.proposition_23_explicit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:44:27.679727+00:00
-- url     : https://prove2.me/theorems/ff89a5ca-3c1a-4893-90a2-7f71a2741d8e
-- title:
--   Proposition 23 of [Lig26], explicit form: the period for the $2\times\Gamma$ instance must be at least $2^{\Gamma}$
-- statement:
--   Let $\Gamma\ge7$, $L=\mathrm{lcm}\{1,\dots,\Gamma\}$, let $A\in\mathbb Z^{2\times\Gamma}$ have columns $A_i=[i;\,i^2]$, and let $f(x)=\sum_ic_ix_i$ on $x\ge0$ ($\infty$ otherwise) with $c_i=L^{\Gamma-i}$. If $M\ge1$ is such that the value function
--
--   $$b\mapsto\min\{c^\top x: Ax=Mb,\ x\in\mathbb Z^\Gamma_{\ge0}\}$$
--
--   is convex extensible along every line in $\mathbb R^2$, then
--
--   $$M\ge2^{\Gamma}.$$
--
--   With $\Gamma=\lfloor\sqrt\Delta\rfloor$ all entries of $A$ are bounded by $\Delta$, so this is the explicit form $M\ge2^{\lfloor\sqrt\Delta\rfloor}=2^{\Omega(\sqrt\Delta)}$ of Proposition 23 of [Lig26]: even for a single fixed IP with two constraints, convexity along lines may require a period superpolynomial in $\Delta$.
--
--   **Formalization Note** Column $j$ (0-indexed) of the matrix is $[j+1;(j+1)^2]$ with cost $L^{\Gamma-1-j}$; the statement extends `IDPDilation.period_lower_bound` (which gives $M\ge L$) by Nair's inequality.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix A, pp. 30-31, Proposition 23 and its proof: 'Let Γ = ⌊√∆⌋ and set L = lcm{1, ..., Γ} = 2^{Ω(Γ)} = 2^{Ω(√∆)} [40]. We construct the 2 × Γ matrix A with columns A_i = [i; i^2] and c_i = L^{Γ−i} ... L divides M, which shows that M ≥ L.' [40] = Nair's bound lcm{1,...,Γ} ≥ 2^Γ for Γ ≥ 7.

import Mathlib
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace IDPDilation

open FourBlockIP.FPT

theorem proposition_23_explicit (Γ : ℕ) (hΓ : 7 ≤ Γ) (f : SepConvexExt Γ)
    (hf : ∀ (j : Fin Γ) (x : ℝ), f.coord j x =
      if 0 ≤ x then (((((Finset.Icc 1 Γ).lcm id : ℕ) : ℝ) ^ (Γ - 1 - j.val) * x : ℝ) : EReal) else ⊤)
    (M : ℕ) (hM : 1 ≤ M)
    (hconv : ∀ Lline : AffineSubspace ℝ (Fin 2 → ℝ), Module.finrank ℝ Lline.direction = 1 →
      ConvexExtensibleOnExt
        (valueFn (Matrix.of fun (a : Fin 2) (j : Fin Γ) => ((j.val + 1 : ℕ) : ℤ) ^ (a.val + 1)) f 0 M)
        {z | castVec z ∈ Lline}) :
    2 ^ Γ ≤ M := by sorry

end IDPDilation
