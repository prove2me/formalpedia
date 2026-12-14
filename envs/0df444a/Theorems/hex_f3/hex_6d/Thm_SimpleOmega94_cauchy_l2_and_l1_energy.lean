-- Prove2me | Theorems.hex_f3.hex_6d.Thm_SimpleOmega94_cauchy_l2_and_l1_energy
-- name    : SimpleOmega94.cauchy_l2_and_l1_energy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T12:52:45.145637+00:00
-- url     : https://prove2.me/theorems/f36dadb0-f187-59a5-8a56-154e5c504763
-- title:
--   Exact L2 Cauchy-pairing energy and prescribed L1 widths (Theorem 5.2 & Corollary 5.3)
-- statement:
--   Let $F$ be an algebraically closed field satisfying frozen positions for rational/polynomial tensor families on cofinite domains $\Omega \subseteq F$ (Theorem 4.1) and the barycenter-minimization extension bound in squared-midpoint spectral spaces (from Proposition 3.2 and Theorem 3.5). Prove the following two Cauchy-pairing energy theorems (Theorem 5.2 and Corollary 5.3):
--
--   1. **Exact $L^2$ Cauchy-pairing energy (Theorem 5.2):** Fix $k \ge 2$, $\Delta_0 \ge 0$, $0 < a_- \le a_+$, and $\varepsilon > 0$. For all sufficiently large $N \ge N_0$ (depending only on $k, \Delta_0, a_-, a_+, \varepsilon$), for every squared-midpoint spectral space $X$ over $F$, every $x_1, \dots, x_k \in X$ of diameter $\le \Delta_0$, every weight vector $a_i \in [a_-, a_+]$ with weighted barycenter $o \in X$ ($r_i := d(o, x_i)$), and every distinct $z_1, \dots, z_k \in F$, there exists $e = e(N) \in \mathbb{N}^k$ with $C(e/2; z) \neq 0$ such that
--   \[
--     \bigl|w_N(e_i) - a_i r_i\bigr| \;\le\; \varepsilon \quad (\forall i)
--     \qquad\text{and}\qquad
--     \biggl|\frac{1}{N} H\bigl(C(e/2; z); x\bigr) - \sum_{i=1}^k a_i r_i^2\biggr| \;\le\; \varepsilon.
--   \]
--   2. **Prescribed $L^1$ widths — Bridge 2 input (Corollary 5.3):** Fix $k \ge 2$, $\Delta_0 \ge 0$, $0 < u_- \le u_+$, and $\varepsilon > 0$. For all sufficiently large $N \ge N_0$, for every squared-midpoint spectral space $X$ over $F$, every $x_1, \dots, x_k \in X$ of diameter $\le \Delta_0$, every $u_i \in [u_-, u_+]$, and every distinct $z_1, \dots, z_k \in F$, putting $H_N(u) := \{h \in \mathbb{N}^k : C(h/2; z) \neq 0,\; w_N(h_i) \le u_i\;\forall i\}$ and $A_N := \bigoplus_{h \in H_N(u)} C(h/2; z)$, we have $H_N(u) \neq \emptyset$, $A_N \neq 0$, and
--   \[
--     \biggl|\frac{1}{N} H(A_N; x) - \inf_{o' \in X} \sum_{i=1}^k u_i\, d(o', x_i)\biggr| \;\le\; \varepsilon.
--   \]

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Theorem 5.2 (Exact `L²` Cauchy-pairing energy) and Corollary 5.3 (Prescribed `L¹` widths —
Bridge 2 input):**
Over an algebraically closed field `F`, assuming
- `hSync` (Theorem 4.1, frozen positions for polynomial coordinate tensor families on cofinite
  domains `Ω ⊆ F`), and
- `hBaryMin` (from Proposition 3.2 + Theorem 3.5: every extension `P_ext` of `X.price hk x` to an
  extra site `y` has weighted squared distance from `y` to `x` at least the barycenter energy of
  `o`),
we obtain uniformly over bounded-diameter tuples `x` in squared-midpoint spectral spaces `X`,
bounded weights, and distinct `z : Fin k → F`:
1. **(Theorem 5.2):** for all large `N`, there exists `e : Fin k → ℕ` with `C(e; z) ≠ 0` such that
   `|w_N(e_i) - a_i d(o, x_i)| ≤ ε` for all `i` and
   `|H(C(e; z); x) / N - ∑_i a_i d(o, x_i)²| ≤ ε`.
2. **(Corollary 5.3):** for all large `N`, letting `H_N(u)` be all `h` with `C(h; z) ≠ 0` and
   `w_N(h_i) ≤ u_i` and `A_N := ⨁_{h ∈ H_N(u)} C(h; z)`, we have `H_N(u)` nonempty, `A_N ≠ 0`, and
   `|H(A_N; x) / N - inf_{o' ∈ X} ∑_i u_i d(o', x_i)| ≤ ε`. -/
theorem cauchy_l2_and_l1_energy
    (F : Type) [Field F] [IsAlgClosed F]
    (hSync : ∀ {k : ℕ} (hk : 1 < k) (H : ScalePrice F k hk)
      {ι : Type} [Fintype ι] (n : ι → Fin (k + 1) → ℕ)
      (U : ∀ i : ι, (∀ s : Fin (k + 1), Fin (n i s)) → Polynomial F)
      (Ω : Set F), Ωᶜ.Finite → ∀ (h_bd : ι → ℝ),
      let T : ι → F → MME.TensorObj F (k + 1) :=
        fun i s => coordTensor F (n i) (fun idx => (U i idx).eval s)
      (∀ (l : List ι) (s : F), l ≠ [] → s ∈ Ω → (∀ i ∈ l, (T i s).t ≠ 0) →
        Price.betaLower (some H)
          (l.foldr (fun i acc => MME.TensorObj.kron (T i s) acc) MME.TensorObj.oneObj) ≤
          (l.map h_bd).sum) →
      ∃ P_ext : Price F (k + 1) (by omega),
        P_ext.scale = H.scale ∧
        Price.Extends (some H) P_ext ∧
        ∀ (i : ι) (s : F), s ∈ Ω → (T i s).t ≠ 0 → P_ext.eval (T i s) ≤ h_bd i)
    (hBaryMin : ∀ (X : SpectralSpace F) [SquaredMidpointSpace X.carrier],
      SquaredMidpointSpace.seg = X.seg →
      ∀ {k : ℕ} (hk : 1 < k) (x : Fin k → X.carrier) (a : Fin k → ℝ) (o : X.carrier),
        (∀ i : Fin k, 0 < a i) →
        (∀ z : X.carrier, ∑ i : Fin k, a i * dist o (x i) ^ 2 ≤
          ∑ i : Fin k, a i * dist z (x i) ^ 2) →
        ∀ (P_ext : Price F (k + 1) (by omega)),
          (X.price hk x).Extends P_ext →
          ∑ i : Fin k, a i * dist o (x i) ^ 2 ≤
            ∑ i : Fin k, a i * P_ext.dist (Fin.castSucc i) (Fin.last k) ^ 2) :
    -- (1) Theorem 5.2: Exact L² Cauchy-pairing energy
    (∀ (k : ℕ) (hk : 1 < k) (Δ₀ a_min a_max ε : ℝ),
      0 ≤ Δ₀ → 0 < a_min → a_min ≤ a_max → 0 < ε →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧
        ∀ (X : SpectralSpace F) [SquaredMidpointSpace X.carrier],
          SquaredMidpointSpace.seg = X.seg →
          ∀ (x : Fin k → X.carrier), (∀ i j : Fin k, dist (x i) (x j) ≤ Δ₀) →
          ∀ (a : Fin k → ℝ), (∀ i : Fin k, a_min ≤ a i ∧ a i ≤ a_max) →
          ∀ (o : X.carrier),
            (∀ z : X.carrier, ∑ i : Fin k, a i * dist o (x i) ^ 2 ≤
              ∑ i : Fin k, a i * dist z (x i) ^ 2) →
          ∀ (z : Fin k → F), Function.Injective z →
          ∀ (N : ℕ), N₀ ≤ N →
            ∃ e : Fin k → ℕ,
              (cauchyTensorObj F z e).t ≠ 0 ∧
              (∀ i : Fin k, |normWidth N (e i) - a i * dist o (x i)| ≤ ε) ∧
              |(X.price hk x).eval (cauchyTensorObj F z e) / (N : ℝ) -
                ∑ i : Fin k, a i * dist o (x i) ^ 2| ≤ ε) ∧
    -- (2) Corollary 5.3: Prescribed L¹ widths (Bridge 2 input)
    (∀ (k : ℕ) (hk : 1 < k) (Δ₀ u_min u_max ε : ℝ),
      0 ≤ Δ₀ → 0 < u_min → u_min ≤ u_max → 0 < ε →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧
        ∀ (X : SpectralSpace F) [SquaredMidpointSpace X.carrier],
          SquaredMidpointSpace.seg = X.seg →
          ∀ (x : Fin k → X.carrier), (∀ i j : Fin k, dist (x i) (x j) ≤ Δ₀) →
          ∀ (u : Fin k → ℝ), (∀ i : Fin k, u_min ≤ u i ∧ u i ≤ u_max) →
          ∀ (z : Fin k → F), Function.Injective z →
          ∀ (N : ℕ), N₀ ≤ N →
            let M_bd : ℕ := Nat.ceil (2 * ((N : ℝ) * u_max / lambdaConst) ^ 2)
            let H_set : Finset (Fin k → Fin (M_bd + 1)) :=
              Finset.univ.filter (fun h =>
                (cauchyTensorObj F z (fun i => (h i).1)).t ≠ 0 ∧
                ∀ i : Fin k, normWidth N (h i).1 ≤ u i)
            let A_N : MME.TensorObj F k :=
              (H_set.toList.map (fun h => cauchyTensorObj F z (fun i => (h i).1))).foldr
                MME.TensorObj.add MME.TensorObj.zeroObj
            H_set.Nonempty ∧
            A_N.t ≠ 0 ∧
            |(X.price hk x).eval A_N / (N : ℝ) -
              sInf { r : ℝ | ∃ o' : X.carrier, r = ∑ i : Fin k, u i * dist o' (x i) }| ≤ ε) := by
  sorry

end SimpleOmega94
