-- Prove2me | Theorems.hex_f9.hex_66.Thm_CoherentZThreshold_remark_6a
-- name    : CoherentZThreshold.remark_6a
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:45.727122+00:00
-- url     : https://prove2.me/theorems/f966a600-23d3-5b2f-9365-ee544aefc29e
-- title:
--   Remark (Sec. VI A), Eqs. (84)–(88): amplitudes as sums over error patterns and the absolute-value bound
-- statement:
--   Fix a CSS code and angles $\theta\in(-\pi/4,\pi/4)^n$. With $a_{\mathbf e}=\prod_j(\cos\theta_j)^{1-e_j}(\mathrm i\sin\theta_j)^{e_j}$:
--   1. $A_{\mathbf s,\mathbf u}=\sum_{\mathbf e:\mathbf eH_X^\top=\mathbf s,\ \mathbf eO_X^\top=\mathbf u}a_{\mathbf e}$ (84)–(85);
--   2. $\frac12\sum_{\mathbf u\ne\mathbf v}B_{\mathbf u,\mathbf v}\le\frac12\sum_{(\mathbf e,\mathbf e'):(\mathbf e+\mathbf e')H_X^\top=0,(\mathbf e+\mathbf e')O_X^\top\ne0}|a_{\mathbf e}a_{\mathbf e'}|=\frac12\sum_{\mathbf c:\mathbf cH_X^\top=0,\mathbf cO_X^\top\ne0}\prod_{j:c_j=1}|\sin2\theta_j|$ (86);
--   3. $\sum_{\mathbf e}|a_{\mathbf e}a_{\mathbf e+\mathbf c}|=\prod_{j:c_j=1}|\sin2\theta_j|$ for every $\mathbf c$ (87);
--   4. if the code is $(r,c)$-QLDPC, $k\ge1$, and all angles equal a fixed $\theta_0\ne0$, then with $t=|\sin2\theta_0|$,
--   $$\frac12\sum_{\mathbf c:\mathbf cH_X^\top=0,\ \mathbf cO_X^\top\ne0}t^{\mathrm{wt}(\mathbf c)}\ \ge\ \frac{t^{d_Z}}2\prod_{i=1}^{m_Z}\big(1+t^{\mathrm{wt}(\mathbf h_Z^{(i)})}\big)\ \ge\ \frac{t^{d_Z}}2(1+t^r)^{m_Z}\quad(88).$$
--
--   Differences from the source:
--   - encoding: a CSS code of Sec. II B with fixed logical matrices $O_X,O_Z$ → `CSSCode n mX mZ k`, bundling $H_X,H_Z,O_X,O_Z$ with full row rank, $H_ZH_X^\top=0$, (5) and (7)–(9); reason: the standing assumptions of Sec. II B as structure fields; the same codes
--   - reading: $d_Z=\min\{\mathrm{wt}(\mathbf e):\mathbf eH_X^\top=0,\ \mathbf eO_X^\top\neq0\}$ (16), a minimum over a set nonempty only when $k\ge1$ → `CSSCode.dZ` (`sInf` in ℕ) with the hypothesis $1\le k$; reason: $d_Z$ is defined only for $k\ge1$; every code to which the paper applies the statement has $k\ge1$
--   - reading: the closing sentence "the last expression grows exponentially in $n$ if $d_Z/n\to0$" → not stated; reason: an informal family-level comment, not a claim about a single code; (88) itself is stated in full
--   - encoding: constants $r$, $c$ bounding the row and column weights of $H_X$, $H_Z$ → `r c : ℕ`; reason: row and column weights are integers, so a real bound $r$ (resp. $c$) is the same condition as $\lfloor r\rfloor$ (resp. $\lfloor c\rfloor$); every constant built from $r$, $c$ ($\Delta_0$, $\delta_{\mathrm{th}}$, $t^r$) is monotone in the direction that makes the natural-number statement imply the real one
--   - reading: the chain (88) through the intermediate sums $\frac12\sum_{S\subseteq[m_Z]}t^{\mathrm{wt}(\mathbf c_0+\sum_{i\in S}\mathbf z_i)}$ and $\frac12\sum_{S}t^{d_Z+\sum_{i\in S}\mathrm{wt}(\mathbf z_i)}$ → the composite inequalities $\frac12\sum_{\mathbf c}t^{\mathrm{wt}(\mathbf c)}\ge\frac{t^{d_Z}}2\prod_i(1+t^{\mathrm{wt}(\mathbf z_i)})\ge\frac{t^{d_Z}}2(1+t^r)^{m_Z}$; reason: the intermediate sums depend on an auxiliary choice of a minimum-weight $\mathbf c_0$ and are steps of the argument; the second intermediate sum equals the product term exactly, and both printed endpoints are stated
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Remark (Sec. VI A), Eqs. (84)–(88), p. 9

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

namespace CoherentZThreshold

/-- **Remark (Sec. VI A), Eqs. (84)–(88)** (p. 9).
(84)–(85) `A_{s,u} = Σ_{e : eH_Xᵀ = s, eO_Xᵀ = u} a_e`;
(86) `½ Σ_{u≠v} B_{u,v} ≤ ½ Σ_{e,e' : (e+e')H_Xᵀ = 0, (e+e')O_Xᵀ ≠ 0} |a_e a_e'|
      = ½ Σ_{c : cH_Xᵀ = 0, cO_Xᵀ ≠ 0} ∏_{j : c_j = 1} |sin 2θ_j|`;
(87) `Σ_e |a_e a_{e+c}| = ∏_{j : c_j = 1} |sin 2θ_j|` for every `c`;
(88) for an `(r, c)`-QLDPC code with `k ≥ 1` and all angles equal to a fixed `θ₀ ≠ 0`, with
`t = |sin 2θ₀|`: `½ Σ_{c : cH_Xᵀ = 0, cO_Xᵀ ≠ 0} t^{wt(c)} ≥ (t^{d_Z}/2) ∏_i (1 + t^{wt(h_Z^(i))})
≥ (t^{d_Z}/2)(1 + t^r)^{m_Z}`. -/
theorem remark_6a {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4) :
    (∀ s u, amp C θ s u =
      ∑ e ∈ Finset.univ.filter (fun e : F2Vec n => C.HX *ᵥ e = s ∧ C.OX *ᵥ e = u), errAmp θ e) ∧
    (1 / 2 * ∑ p ∈ Finset.univ.filter (fun p : F2Vec k × F2Vec k => p.1 ≠ p.2), pairOverlap C θ p.1 p.2 ≤
        1 / 2 * ∑ p ∈ Finset.univ.filter (fun p : F2Vec n × F2Vec n =>
            C.HX *ᵥ (p.1 + p.2) = 0 ∧ C.OX *ᵥ (p.1 + p.2) ≠ 0), ‖errAmp θ p.1 * errAmp θ p.2‖ ∧
      1 / 2 * ∑ p ∈ Finset.univ.filter (fun p : F2Vec n × F2Vec n =>
            C.HX *ᵥ (p.1 + p.2) = 0 ∧ C.OX *ᵥ (p.1 + p.2) ≠ 0), ‖errAmp θ p.1 * errAmp θ p.2‖ =
        1 / 2 * ∑ c ∈ Finset.univ.filter (fun c : F2Vec n => C.HX *ᵥ c = 0 ∧ C.OX *ᵥ c ≠ 0),
          ∏ j ∈ supp c, |Real.sin (2 * θ j)|) ∧
    (∀ c : F2Vec n, ∑ e : F2Vec n, ‖errAmp θ e * errAmp θ (e + c)‖ =
      ∏ j ∈ supp c, |Real.sin (2 * θ j)|) ∧
    (∀ r c' : ℕ, C.IsQLDPC r c' → 1 ≤ k → ∀ θ₀ : ℝ, θ₀ ≠ 0 → (∀ j, θ j = θ₀) →
      ∀ t : ℝ, t = |Real.sin (2 * θ₀)| →
        t ^ C.dZ / 2 * ∏ i : Fin mZ, (1 + t ^ wt (C.HZ i)) ≤
            1 / 2 * ∑ c ∈ Finset.univ.filter (fun c : F2Vec n => C.HX *ᵥ c = 0 ∧ C.OX *ᵥ c ≠ 0),
              t ^ wt c ∧
          t ^ C.dZ / 2 * (1 + t ^ r) ^ mZ ≤ t ^ C.dZ / 2 * ∏ i : Fin mZ, (1 + t ^ wt (C.HZ i))) := by sorry

end CoherentZThreshold
