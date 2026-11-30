-- Prove2me | Theorems.hex_f5.hex_52.Thm_CEPolytopeHard_Red_ce_fixed_set
-- name    : CEPolytopeHard.Red.ce_fixed_set
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:22:16.579668+00:00
-- url     : https://prove2.me/theorems/f55225a1-15bb-52a7-8172-4e9add63a9ef
-- title:
--   Claim 4.4 in fixed-set form: a correlated equilibrium of the lifted game yields a fixed set of $g$
-- statement:
--   Consider the lifted game of p.22–23 on coordinates $\iota$ ($D=|\iota|$): players $x$, $y$ and $q\ge1$ copies, each with strategy set the product of copies of the polytope (13), weight $M\ge1$, and utilities
--   $$u_x=\tfrac{2}{D(1+qM)}\langle x,y+M\textstyle\sum_jz^{(j)}\rangle-c(s_x),\quad u_y=\tfrac2D\langle y,\tilde g(z)\rangle-c(s_y),\quad u_j=\tfrac2D\langle z^{(j)},x\rangle-c(s_j),$$
--   where $g,\tilde g$ map into $[0,1]^\iota$ and $\|\tilde g(z)-g(x)\|_2\le 3q\big(\sum_j\|z^{(j)}-x\|_2^2\big)^{1/2}$. Let $\mu$ be an $\epsilon$-correlated equilibrium and $\rho=\sqrt{\epsilon+4^{-(m+1)}}$. Then there are $k\le|\operatorname{supp}\mu|$ points $X_1,\dots,X_k$, each the $x$-strategy of a supported profile, a stochastic matrix $P$ and a stationary distribution $\pi$ with
--   $$\sum_i\pi_i\Big\|X_i-\sum_jP_{ij}g(X_j)\Big\|_2\ \le\ \eta=2(1+qM)\rho+3q\sqrt{M^{-1}+(2q+1)\rho}.$$
--
--   That is, the $x$-strategies of an approximate correlated equilibrium form an $\eta$-fixed set of $g$ (Definition 3.2), with the same $\eta$ as in (15). It replaces the combination of Claim 4.4 with the duality of Theorem 3.3 by a direct construction of the Markov chain.
-- source:
--   Anagnostides–Daskalakis–Farina–Golowich–Sandholm–Zhang, The Complexity of Correlated Equilibria Beyond Normal-Form Games, arXiv:2605.17665 (STOC 2027 submission #988), Claim 4.4 and (15), p.23–24, combined with Theorem 3.3, p.13 (Definition 3.2 of fixed sets)

import Mathlib
import Definitions.hex_23.hex_28.Def_CEPolytopeHard_nnorm
import Definitions.hex_39.hex_db.Def_CEPolytopeHard_IsStochastic
import Definitions.hex_49.hex_d8.Def_CEPolytopeHard_IsApproxCE
import Definitions.hex_f2.hex_f5.Def_CEPolytopeHard_liftedGame

set_option autoImplicit false

namespace CEPolytopeHard.Red

/-- **Claim 4.4 in fixed-set form** (Anagnostides–Daskalakis–Farina–Golowich–Sandholm–Zhang,
*The Complexity of Correlated Equilibria Beyond Normal-Form Games*, arXiv:2605.17665, Claim 4.4,
p.23: "Let µ be an ϵ-correlated equilibrium of the constructed game and ρ = √(ϵ + 4^{−(m+1)}). The
x-marginal of µ is an η-convex EFP of g, where η = 2(1 + qM)ρ + 3q√(M^{−1} + (2q + 1)ρ)", combined
with Theorem 3.3, p.13: the support of an η-convex EFP is an η-fixed set).
For an `ε`-correlated equilibrium `μ` of the lifted game (players `x`, `y` and `q` copies, weight
`M ≥ 1`, copy map `g̃` with values in `[0,1]` and `‖g̃(z) − g(x)‖ ≤ 3q (∑_j ‖z_j − x‖²)^{1/2}`), there
are at most `|supp μ|` points `X_i` of player `x`'s supported strategies, a stochastic matrix `P`
and a stationary distribution `π` forming an `η`-fixed set of `g` (Definition 3.2) with the same `η`.
**Formalization Note** The points are indexed by `Fin k` and may repeat. -/
theorem ce_fixed_set {ι : Type} [Fintype ι] [Nonempty ι] (m q : ℕ) (hq : 1 ≤ q) (M : ℝ)
    (hM : 1 ≤ M) (g : (ι → ℝ) → ι → ℝ)
    (hg : ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, g x ∈ Set.Icc (0 : ι → ℝ) 1)
    (gt : (Fin q → ι → ℝ) → ι → ℝ)
    (hgt : ∀ z : Fin q → ι → ℝ, (∀ j, z j ∈ Set.Icc (0 : ι → ℝ) 1) → gt z ∈ Set.Icc (0 : ι → ℝ) 1)
    (h14 : ∀ (z : Fin q → ι → ℝ) (x : ι → ℝ), (∀ j, z j ∈ Set.Icc (0 : ι → ℝ) 1) →
      x ∈ Set.Icc (0 : ι → ℝ) 1 →
        nnorm (gt z - g x) ≤ 3 * q * Real.sqrt (∑ j, nnorm (z j - x) ^ 2))
    (ε : ℝ) (μ : (Role q → LStrat ι m) →₀ ℝ)
    (hμ : IsApproxCE (E := fun _ : Role q => LStrat ι m) (fun _ => LStratSet ι m)
      (gameUtility m q M gt) ε μ) :
    ∃ (k : ℕ) (P : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → ℝ) (X : Fin k → ι → ℝ),
      k ≤ μ.support.card ∧ IsStochastic P ∧ IsStationary P π ∧
      (∀ i, X i ∈ Set.Icc (0 : ι → ℝ) 1) ∧ (∀ i, ∃ s ∈ μ.support, X i = projX (s none)) ∧
      ∑ i, π i * nnorm (X i - ∑ j, P i j • g (X j)) ≤
        2 * (1 + q * M) * Real.sqrt (ε + (4 : ℝ) ^ (-((m : ℤ) + 1))) +
          3 * q * Real.sqrt (M⁻¹ + (2 * q + 1) * Real.sqrt (ε + (4 : ℝ) ^ (-((m : ℤ) + 1)))) := by sorry

end CEPolytopeHard.Red
