-- Prove2me | Theorems.hex_fc.hex_aa.Thm_STOC2027BoolCSP_Approximation_lemma_7_1_G0_props
-- name    : STOC2027BoolCSP.Approximation.lemma_7_1_G0_props
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:44:19.769399+00:00
-- url     : https://prove2.me/theorems/fcaa1043-b7a8-4601-a975-8e227ce3ebb7
-- title:
--   Lemma 7.1 (analytic part): $G_0\in\mathcal F$, $G_0\succeq\lambda I$, radii $\lambda/2$ and $2D$
-- statement:
--   Fix $k\ge5$, $m=k+1$ and $\lambda=\frac1{2M+4m}$. For a conjunction instance with $n$ variables and $M$ clauses, let $D=n+1+M$, let $\mathcal A$ be the affine space of symmetric $D\times D$ matrices with unit shared diagonals, $G_{e,z_C}=G_{z_C,z_C}$ and $G_{d_i,z_C}=\sigma_{C,i}G_{z_C,z_C}$, let $\mathcal F=\{G\in\mathcal A:G\succeq0\}$, and let $G_0$ be the explicit rational matrix of Lemma 7.1. Then:
--
--   1. there is a constant $c_k$, depending only on $k$, bounding the code length of every entry of $G_0$;
--   2. $G_0\in\mathcal F$;
--   3. $G_0\succeq\lambda I_D$;
--   4. every $E$ with $G_0+E\in\mathcal A$ and $\|E\|_F\le\lambda/2$ satisfies $G_0+E\in\mathcal F$;
--   5. every $G\in\mathcal F$ satisfies $\|G-G_0\|_F\le 2D$.
--
--   Items 2–5 are the analytic content of Lemma 7.1: they give the inner radius $\lambda/2$ and outer radius $2D$ of the feasible slice about a rational centre, as required by the rational ellipsoid method for (32). Item 1 is the "polynomial bit length" assertion; here the entries lie in a finite set depending on $k$.
-- source:
--   Zheng, He, Xie, Approximation and Even Arity Hardness for Boolean Constraint Satisfaction, STOC 2027 submission #40, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/40.pdf, Section 7.1, Lemma 7.1 and its proof, printed p. 13

import Mathlib
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_d5.hex_97.Def_STOC2027BoolCSP_Approximation_InteriorPoint

namespace STOC2027BoolCSP.Approximation

/-- Lemma 7.1, analytic part (printed p. 13): the explicit matrix `G₀` lies in `𝓕`, satisfies
`G₀ ⪰ λ I_D` with `λ = 1/(2M + 4m)`, `m = k + 1`, and
`G₀ + {E ∈ L : ‖E‖_F ≤ λ/2} ⊆ 𝓕 ⊆ G₀ + {E ∈ L : ‖E‖_F ≤ 2D}`, `D = n + 1 + M`; moreover its
entries have codes of length bounded by a constant depending only on `k`. -/
theorem lemma_7_1_G0_props (k : ℕ) (hk : 5 ≤ k) :
    (∃ c : ℕ, ∀ (C : ConjInstance k) (i j : Idx C.n C.M), (ratCode (G0mat C i j)).length ≤ c) ∧
    ∀ C : ConjInstance k,
      C.Feasible (ratToReal (G0mat C)) ∧
      (ratToReal (G0mat C) - ((1 : ℝ) / (2 * C.M + 4 * (k + 1))) • (1 : Matrix _ _ ℝ)).PosSemidef ∧
      (∀ E : Matrix (Idx C.n C.M) (Idx C.n C.M) ℝ, C.InAffine (ratToReal (G0mat C) + E) →
        frobNorm E ≤ ((1 : ℝ) / (2 * C.M + 4 * (k + 1))) / 2 →
          C.Feasible (ratToReal (G0mat C) + E)) ∧
      (∀ G : Matrix (Idx C.n C.M) (Idx C.n C.M) ℝ, C.Feasible G →
        frobNorm (G - ratToReal (G0mat C)) ≤ 2 * ((C.n : ℝ) + 1 + C.M)) := by sorry

end STOC2027BoolCSP.Approximation
