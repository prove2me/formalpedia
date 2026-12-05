-- Prove2me | Theorems.hex_f5.hex_73.Thm_WeilConjectures_ArtinApprox_Jacobian_exists_jacobian_minor
-- name    : WeilConjectures.ArtinApprox.Jacobian.exists_jacobian_minor
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:37.313343+00:00
-- url     : https://prove2.me/theorems/f573721c-8c67-54e8-8548-e5712ea0eed3
-- title:
--   Jacobian minor at a prime with formally smooth residue field
-- statement:
--   Let $I$ be a prime of $K[x_\sigma]$ with $\kappa(I)$ formally smooth over $K$. There are $h=\dim_{\kappa(I)}$ of the cotangent space of $K[x]_I$, $f_1,\dots,f_h\in I$ generating $IK[x]_I$, an injective choice of $h$ variables whose jacobian minor is not in $I$, and $q\notin I$ with $qI\subseteq(f_1,\dots,f_h)$.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemma 5.9 and the reductions (5.6)–(5.9), pp. 46–47 (Numdam PDF pp. 25–26). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open IsLocalRing MvPolynomial
universe u v
variable {K : Type u} [Field K] {σ : Type v} [Fintype σ]

theorem WeilConjectures.ArtinApprox.Jacobian.exists_jacobian_minor (I : Ideal (MvPolynomial σ K)) [I.IsPrime]
    [Algebra.FormallySmooth K (ResidueField (Localization.AtPrime I))] :
    ∃ (h : ℕ) (f : Fin h → MvPolynomial σ K) (e : Fin h → σ),
      (∀ i, f i ∈ I) ∧ Function.Injective e ∧
      h = Module.finrank (ResidueField (Localization.AtPrime I))
        (CotangentSpace (Localization.AtPrime I)) ∧
      (Ideal.span (Set.range f)).map (algebraMap _ (Localization.AtPrime I)) =
        I.map (algebraMap _ (Localization.AtPrime I)) ∧
      (Matrix.of fun i j ↦ pderiv (e j) (f i)).det ∉ I ∧
      ∃ q ∉ I, ∀ g ∈ I, q * g ∈ Ideal.span (Set.range f) := by sorry
