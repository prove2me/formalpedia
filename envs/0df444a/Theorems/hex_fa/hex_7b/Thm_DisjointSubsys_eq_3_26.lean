-- Prove2me | Theorems.hex_fa.hex_7b.Thm_DisjointSubsys_eq_3_26
-- name    : DisjointSubsys.eq_3_26
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:10:06.530615+00:00
-- url     : https://prove2.me/theorems/fa7bb340-7755-5f9c-948c-95e1b2ea90fb
-- title:
--   Eq. (3.26) (corrected: initial state a product across A|B, fully separable at odd depth) — $\rho_A(U_t)$ stays $\delta$-far from $I_A/D_A$ for $t\le\lfloor n_A/(2m)-\ln(1/(1-\delta))/(2m\ln q)\rfloor$
-- statement:
--   Let $n$ be even and $q\ge2$, and let $A$ consist of $m\ge1$ disjoint intervals alternating with the $m$ intervals of its complement on the ring (lengths $\ell_k\ge1$, $\sum_k\ell_k=n$, any position), with $n_A=|A|$ and $D_A=q^{n_A}$. Let $|\varphi\rangle$ be a unit vector and $0<\delta<1$. Then for every depth $t$ with
--   $$t\le\Big\lfloor\frac{n_A}{2m}-\frac{1}{2m\ln q}\ln\frac1{1-\delta}\Big\rfloor$$
--   such that either $|\varphi\rangle$ is fully separable, or $t$ is even and $|\varphi\rangle=|u\rangle_A\otimes|w\rangle_B$ is a product across $A|B$, and every choice of the two-qudit unitary gates of the brickwork circuit $U_t$:
--   1. $\operatorname{rank}\rho_A(U_t)\le q^{2tm}$;
--   2. $D\big(\rho_A(U_t),I_A/D_A\big)\ge\delta$: $\rho_A(U_t)$ remains at least $\delta$-far from the maximally mixed state.
--
--   Differences from the source:
--   - correction: |φ⟩ an arbitrary fixed initial state (Section 3, p. 22) → |φ⟩ a product u ⊗ w across A|B when t is even, and fully separable (IsProductVec φ, the state of p. 23) when t is odd (the hypothesis is: IsProductVec φ ∨ (Even t ∧ φ product across A|B)); reason: the text bounds how much the rank 'can increase' 'after t even layers', i.e. it assumes initial rank one and even t. For φ maximally entangled between A and part of B, ρ_A(U_0) = I_A/D_A, so the claim fails at t = 0 whenever the floor is ≥ 0. A product state across A|B only is not enough at odd t: q = 2, m = 1, n_a = n_b = 4, A = sites 1-4, φ = Φ_{12} ⊗ Φ_{34} ⊗ Φ_{56} ⊗ Φ_{70} (Bell pairs inside A and inside B), δ = 1/2 gives floor(2 − 1/2) = 1, and the depth-1 circuit with SWAP on (0,1) and (4,5) makes ρ_A = I_A/16, D = 0 < δ. For φ a product across A|B and even t each boundary bond is crossed t/2 times (operator Schmidt rank ≤ q² each), and for fully separable φ the light-cone count gives rank ≤ q^t per boundary at every t ≥ 0; both cases of the printed claim are kept. See DISPROOF.md
--   - generalization: a subsystem composed of m equal-size, disjoint intervals → m disjoint intervals of arbitrary lengths ℓ_k ≥ 1 (A-intervals and B-intervals), n_A = |A|; reason: the rank argument counts only the 2m boundaries of A; equal lengths ℓ_k = n_a (even k) is the special case
--   - reading: 'after t even layers … the rank … can increase by at most q^{2t×m}' and 'for t ≤ ⌊…⌋ (3.26)' → every natural t ≤ ⌊…⌋, even or odd (odd t with a fully separable φ); reason: (3.26) quantifies over all integers t below the floor; for a fully separable φ the bound q^{2tm} also holds at odd t
--   - encoding: U_t ∼ ν_t, 'regardless of the gate set' → every assignment g of unitary two-qudit gates in the brickwork pattern; reason: the claim holds for every circuit in the support of ν_t, as the text says
-- source:
--   Fan, Hunter-Jones, Karch, Kum, Mittal, Quantum Complexity Dynamics for Disjoint Subsystems, arXiv:2609.00126v1, Eq. (3.26), pp. 27-28

import Mathlib
import Definitions.hex_c6.hex_b0.Def_DisjointSubsys_States
import Definitions.hex_43.hex_7c.Def_DisjointSubsys_Brickwork
import Definitions.hex_c9.hex_ff.Def_DisjointSubsys_Subsystem

noncomputable section

namespace DisjointSubsys

open Matrix

/-- **Eq. (3.26)** (Far from thermal before thermalization; arXiv:2609.00126v1, pp. 27–28),
corrected: the initial state is a product across `A|B`, and fully separable when the depth `t`
is odd. On a ring of `n` (even) qudits of local dimension `q ≥ 2`, let `A` consist of `m ≥ 1` disjoint intervals alternating with the `m`
intervals of its complement (lengths `ℓ k ≥ 1`, `Σ ℓ k = n`, any position `r`), `n_A = |A|`,
`D_A = q^{n_A}`. Let `φ` be a unit vector and `0 < δ < 1`. For every depth `t` with
`t ≤ ⌊n_A/(2m) − ln(1/(1−δ))/(2m ln q)⌋` such that `φ` is fully separable, or `t` is even and
`φ = u ⊗ w` is a product across `A|B` (the paper's "after t even layers"), and every choice of the two-qudit unitary gates of the
brickwork circuit `U_t`:
1. `rank ρ_A(U_t) ≤ q^{2tm}`;
2. `D(ρ_A(U_t), I_A/D_A) ≥ δ` (`ρ_A(U_t)` remains `δ`-far from the maximally mixed state). -/
theorem eq_3_26 (q n m : ℕ) (hq : 2 ≤ q) (hn : Even n) (hm : 1 ≤ m)
    (ℓ : Fin (2 * m) → ℕ) (hℓ : ∀ k, 1 ≤ ℓ k) (hsum : ∑ k, ℓ k = n) (r : Fin n)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (φ : Config q n → ℂ) (hφ : IsUnitVec φ)
    (t : ℕ)
    (hprod : IsProductVec φ ∨
      (Even t ∧ ∃ (u : (altSubsystem ℓ r → Fin q) → ℂ)
          (w : ({k : Fin n // k ∉ altSubsystem ℓ r} → Fin q) → ℂ),
        ∀ x z, φ (merge (altSubsystem ℓ r) x z) = u x * w z))
    (ht : (t : ℝ) ≤ ((⌊((altSubsystem ℓ r).card : ℝ) / (2 * m) -
        1 / (2 * m * Real.log q) * Real.log (1 / (1 - δ))⌋ : ℤ) : ℝ))
    (g : Fin t → Fin (n / 2) → Gate q) :
    (rhoA (altSubsystem ℓ r) (brickwork g) φ).rank ≤ q ^ (2 * t * m) ∧
    δ ≤ traceDistance (rhoA (altSubsystem ℓ r) (brickwork g) φ)
      (maxMixed (altSubsystem ℓ r → Fin q)) := by sorry

end DisjointSubsys
