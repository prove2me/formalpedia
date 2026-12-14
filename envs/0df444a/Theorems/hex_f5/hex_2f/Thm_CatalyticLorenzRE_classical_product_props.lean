-- Prove2me | Theorems.hex_f5.hex_2f.Thm_CatalyticLorenzRE_classical_product_props
-- name    : CatalyticLorenzRE.classical_product_props
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:18:55.583862+00:00
-- url     : https://prove2.me/theorems/f52fac49-1a29-5153-9b39-67e63ec5702f
-- title:
--   Classical product properties (Appendix D 2 a) — h_X ⊙ h_Y = h_{X⊗Y}; well defined, admissible, commutative, associative, affine, monotone, Lipschitz (D.19), thresholds RS, agrees with (D.15)
-- statement:
--   **Classical product properties.** (i) $h_X\odot h_Y=h_{X\otimes Y}$ on $[0,\infty)$ for finite classical $X,Y$ (D.17). For admissible curves $h,h',k,k',l$: (ii) for all sequences of classical pairs $X_n\in L_R$, $Y_n\in L_S$ with $h_{X_n}\to h$, $h_{Y_n}\to k$ uniformly, $h_{X_n}\odot h_{Y_n}\to h\odot k$ uniformly (the limit exists and does not depend on the approximations); (iii) $h\odot k$ is admissible; (iv) $h\odot k=k\odot h$; (v) $(h\odot k)\odot l=h\odot(k\odot l)$; (vi) $\odot$ is affine in each argument under convex combinations; (vii) $\odot$ is order preserving in each argument; (viii) $\|h\odot k-h'\odot k'\|_\infty\le\|h-h'\|_\infty+\|k-k'\|_\infty$ (D.19); (ix) if $h$ vanishes for $\gamma\ge R$ and $k$ for $\gamma\ge S$ then $h\odot k$ vanishes for $\gamma\ge RS$; (x) for classical $k=h_Y$, $h\odot k$ agrees with (D.15). All identities on $[0,\infty)$.
--
--   Differences from the source:
--   - encoding: h ⊙ k for arbitrary admissible curves "by uniform classical approximation" (Definition 17) → `cprod h k γ` = the common limit of (h_{X_n} ⊙ h_{Y_n})(γ) over all approximating sequences in fixed sectors (`ProdLimit`), 0 if none; reason: the paper's definition; existence and independence of the limit are the conjuncts of `classical_product_props`, not built into the definition
--   - encoding: ‖f‖∞ = sup_{γ⩾0} |f(γ)| (9) → `supNorm f = ⨆ γ : Ici 0, |f γ|` (real supremum); reason: every function it is applied to here is bounded (curves take values in [0,1]), so the real supremum is the paper's
--   - encoding: ‖f_n − g‖∞ → 0 → `UnifConv`: ∀ ε > 0, ∃ N, ∀ n ⩾ N, ∀ γ ⩾ 0, |f_n(γ) − g(γ)| ⩽ ε; reason: equivalent to convergence of the sup distance to 0
--   - encoding: "affine … in each argument" → equality under convex combinations (1 − t)h + t h′, t ∈ [0,1], in each argument; reason: admissible curves form a convex set; affinity on it means preservation of convex combinations
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Classical product properties (Appendix D 2 a), p. 21

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_1b.hex_36.Def_CatalyticLorenzRE_Curves

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Classical product properties** (arXiv:2607.01712v4, Appendix D 2 a, (D.17)-(D.19), p. 21).
`h_X ⊙ h_Y = h_{X⊗Y}` for finite classical `X, Y`; for admissible curves the uniform classical
approximation defining `h ⊙ k` converges (to a limit independent of the approximations); `h ⊙ k`
is admissible, commutative, associative, affine and order preserving in each argument, satisfies
`‖h ⊙ k - h̃ ⊙ k̃‖∞ ⩽ ‖h - h̃‖∞ + ‖k - k̃‖∞`, vanishes for `γ ⩾ RS` when `h` vanishes for `γ ⩾ R` and
`k` for `γ ⩾ S`, and agrees with (D.15) when `k` is classical. -/
theorem classical_product_props :
    (∀ X Y : CPair, X.IsFin → Y.IsFin → ∀ γ : ℝ, 0 ≤ γ →
      cprod X.curve Y.curve γ = (X.toPair.tensor Y.toPair).hockey γ) ∧
    (∀ h k : ℝ → ℝ, IsAdmissible h → IsAdmissible k → ∀ (R S : ℝ) (X Y : ℕ → CPair),
      ApproxSeq h R X → ApproxSeq k S Y →
        UnifConv (fun n => cprodCl (X n).curve (Y n)) (cprod h k)) ∧
    (∀ h k : ℝ → ℝ, IsAdmissible h → IsAdmissible k → IsAdmissible (cprod h k)) ∧
    (∀ h k : ℝ → ℝ, IsAdmissible h → IsAdmissible k →
      ∀ γ : ℝ, 0 ≤ γ → cprod h k γ = cprod k h γ) ∧
    (∀ h k l : ℝ → ℝ, IsAdmissible h → IsAdmissible k → IsAdmissible l →
      ∀ γ : ℝ, 0 ≤ γ → cprod (cprod h k) l γ = cprod h (cprod k l) γ) ∧
    (∀ h h' k : ℝ → ℝ, IsAdmissible h → IsAdmissible h' → IsAdmissible k →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ γ : ℝ, 0 ≤ γ →
        cprod (fun x => (1 - t) * h x + t * h' x) k γ =
            (1 - t) * cprod h k γ + t * cprod h' k γ ∧
          cprod k (fun x => (1 - t) * h x + t * h' x) γ =
            (1 - t) * cprod k h γ + t * cprod k h' γ) ∧
    (∀ h h' k : ℝ → ℝ, IsAdmissible h → IsAdmissible h' → IsAdmissible k →
      (∀ γ : ℝ, 0 ≤ γ → h' γ ≤ h γ) →
        ∀ γ : ℝ, 0 ≤ γ → cprod h' k γ ≤ cprod h k γ ∧ cprod k h' γ ≤ cprod k h γ) ∧
    (∀ h h' k k' : ℝ → ℝ, IsAdmissible h → IsAdmissible h' → IsAdmissible k →
      IsAdmissible k' →
        supNorm (fun γ => cprod h k γ - cprod h' k' γ) ≤
          supNorm (fun γ => h γ - h' γ) + supNorm (fun γ => k γ - k' γ)) ∧
    (∀ (h k : ℝ → ℝ) (R S : ℝ), IsAdmissible h → IsAdmissible k → VanishesFrom h R →
      VanishesFrom k S → VanishesFrom (cprod h k) (R * S)) ∧
    (∀ h : ℝ → ℝ, IsAdmissible h → ∀ Y : CPair, Y.IsFin →
      ∀ γ : ℝ, 0 ≤ γ → cprod h Y.curve γ = cprodCl h Y γ) := by sorry

end CatalyticLorenzRE
