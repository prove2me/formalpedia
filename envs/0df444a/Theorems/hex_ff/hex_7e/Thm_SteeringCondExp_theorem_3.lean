-- Prove2me | Theorems.hex_ff.hex_7e.Thm_SteeringCondExp_theorem_3
-- name    : SteeringCondExp.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:33:59.239478+00:00
-- url     : https://prove2.me/theorems/ff7e4afb-2c9a-55fe-b523-4fdc03a7869e
-- title:
--   Theorem 3 — ensembles lift ⇔ state-preserving left inverse ⇔ isomorphism onto a subalgebra with a state-preserving conditional expectation
-- statement:
--   Let $\omega,\varphi$ be normal states (not necessarily faithful) on JBW\*-algebras $M,N$ with supports $f=\operatorname{supp}\omega$, $e=\operatorname{supp}\varphi$, and $\alpha:(N,\varphi)\to(M,\omega)$ a state-preserving normal unital positive map. Equivalent:
--   (a) every ensemble $\{\varphi_x\}$ on $N$ with average $\varphi$ lifts to an ensemble $\{\omega_x\}$ on $M$ with average $\omega$ and $\varphi_x=\omega_x\circ\alpha$;
--   (b) every $\varphi_1\in N_*$ with $0\le\varphi_1\le\varphi$ is $\omega_1\circ\alpha$ for some $\omega_1\in M_*$ with $0\le\omega_1\le\omega$;
--   (c) some state-preserving normal unital positive $\beta:(M,\omega)\to(N,\varphi)$ satisfies $P_e\circ\beta\circ\alpha|_{N_e}=\mathrm{id}_{N_e}$;
--   (d) $\hat\alpha=P_f\circ\alpha|_{N_e}$ is a J\*-isomorphism of $N_e$ onto a JBW\*-subalgebra $L\subset M_f$ which admits an $\omega$-preserving normal conditional expectation $E:M_f\to L$.
--   If $M,N$ are von Neumann algebras and $\alpha$ is completely positive, then $\beta$ can be chosen completely positive, $L$ is a von Neumann algebra and $\hat\alpha$ is a \*-isomorphism.
--
--   Differences from the source:
--   - encoding: JBW*-algebra with separable predual [58] → JBWStarAlgebra: complex Banach Jordan *-algebra with unit, JB*-norm axioms and a closed separable subspace of the dual whose evaluation map is a bijective isometry onto the dual of that subspace; reason: a JBW*-algebra is a JB*-algebra that is a dual Banach space; its predual is unique
--   - encoding: normal (ultraweakly continuous) map between JBW*-algebras → f ∘ α ∈ N_* for every f ∈ M_* (IsNormalMap); reason: a bounded map is weak*-continuous iff its adjoint preserves the preduals; positive unital maps are bounded
--   - encoding: ensemble on a JBW*-algebra (countable index set), Σ_x ω_x = ω → family over any countable type ι : Type of normal positive functionals with pointwise unconditional sums; reason: for positive normal functionals pointwise and norm convergence in the predual agree
--   - encoding: supp ω, supp ϕ (support projections) → universally quantified projections e, f with IsSupportOf (smallest projection of value 1); reason: the support projection of a normal state exists and is unique [58]
--   - encoding: corner eMe as a JBW*-algebra, P_e the cut-down → the set corner e = range of x ↦ {e x e} in M, maps restricted to it; reason: the corner is the range of P_e (p. 11); no instance changes
--   - encoding: M, N von Neumann algebras (as JBW*-algebras with a ∘ b = ½(ab + ba)) → types carrying a C*-algebra structure and a JBW*-structure on the same Banach *-space with jmul a b = ½(ab + ba) (IsWStar); reason: a C*-algebra with a predual is a W*-algebra, i.e. (Sakai) a von Neumann algebra
--   - encoding: α̂ is a J*-isomorphism of N_e onto a JBW*-subalgebra L ⊂ M_f → L := α̂(N_e); α̂ injective on N_e, Jordan- and *-multiplicative there, and L a JBW*-subalgebra with unit f; reason: surjectivity onto L is automatic for L = α̂(N_e)
--   - reading: cp clause "If M and N are von Neumann algebras and α is cp, then β can be chosen cp, L is a von Neumann algebra and α̂ is a *-isomorphism" (under the equivalent conditions) → for W*-algebras and cp α satisfying (b): a cp β as in (c) exists, L is closed under the associative product, and α̂(xy) = α̂(x)α̂(y) on N_e; reason: the clause refers to the situation of the equivalent conditions; (b) is one of them
-- source:
--   arXiv:2608.10783v1, Theorem 3, p. 11 (PDF page 11)

import Mathlib
import Definitions.hex_01.hex_c3.Def_SteeringCondExp_JBWStar

open SteeringCondExp.JBWStarAlgebra
open scoped ComplexOrder

universe u v

namespace SteeringCondExp

/-- Theorem 3 (arXiv:2608.10783v1, p. 11): let `ω`, `ϕ` be normal states on JBW*-algebras `M`,
`N` (not necessarily faithful) with support projections `f = supp ω`, `e = supp ϕ`, and let
`α : (N, ϕ) → (M, ω)` be a state-preserving normal unital positive map. Equivalent:
(a) every (countable) ensemble `{ϕ_x}` on `N` with average `ϕ` lifts to an ensemble `{ω_x}` on
    `M` with average `ω` and `ϕ_x = ω_x ∘ α`;
(b) every `ϕ₁ ∈ N_*` with `0 ≤ ϕ₁ ≤ ϕ` is `ω₁ ∘ α` for some `ω₁ ∈ M_*` with `0 ≤ ω₁ ≤ ω`;
(c) some state-preserving normal unital positive `β : (M, ω) → (N, ϕ)` has
    `P_e ∘ β ∘ α|_{N_e} = id_{N_e}`;
(d) `α̂ = P_f ∘ α|_{N_e}` is a J*-isomorphism of `N_e` onto a JBW*-subalgebra `L` of `M_f` which
    admits an `ω`-preserving normal conditional expectation `E : M_f → L`.
If `M`, `N` are von Neumann algebras and `α` is completely positive, then `β` can be chosen
completely positive, `L` is a von Neumann algebra and `α̂` is a *-isomorphism. -/
theorem theorem_3 :
    (∀ {M : Type u} {N : Type v}
      [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
      [StarAddMonoid M] [StarModule ℂ M] [JBWStarAlgebra M]
      [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
      [StarAddMonoid N] [StarModule ℂ N] [JBWStarAlgebra N]
      (ω : M → ℂ) (ϕ : N → ℂ) (f : M) (e : N),
      IsNormalState ω → IsNormalState ϕ → IsSupportOf ω f → IsSupportOf ϕ e →
      ∀ α : N →ₗ[ℂ] M, IsNUP α → IsStatePreserving α ϕ ω →
      List.TFAE
        [∀ (ι : Type) [Countable ι] (ϕx : ι → N → ℂ), IsEnsembleFor ϕx ϕ →
           ∃ ωx : ι → M → ℂ, IsEnsembleFor ωx ω ∧ ∀ i y, ωx i (α y) = ϕx i y,
         ∀ ϕ₁ : N → ℂ, IsNormalPosFun ϕ₁ → FunLE ϕ₁ ϕ →
           ∃ ω₁ : M → ℂ, IsNormalPosFun ω₁ ∧ FunLE ω₁ ω ∧ ∀ y, ω₁ (α y) = ϕ₁ y,
         ∃ β : M →ₗ[ℂ] N, IsNUP β ∧ IsStatePreserving β ω ϕ ∧
           ∀ x ∈ corner e, cutDown e (β (α x)) = x,
         Set.InjOn (fun x => cutDown f (α x)) (corner e) ∧
           (∀ x ∈ corner e, ∀ y ∈ corner e,
             cutDown f (α (jmul x y)) = jmul (cutDown f (α x)) (cutDown f (α y))) ∧
           (∀ x ∈ corner e, cutDown f (α (star x)) = star (cutDown f (α x))) ∧
           IsJBWSubalgebra ((fun x => cutDown f (α x)) '' corner e) f ∧
           ∃ E : M →ₗ[ℂ] M, IsCondExpOnto (corner f) ((fun x => cutDown f (α x)) '' corner e) f E ∧
             ∀ x ∈ corner f, ω (E x) = ω x]) ∧
    (∀ {M : Type u} {N : Type v} [CStarAlgebra M] [JBWStarAlgebra M] [CStarAlgebra N]
      [JBWStarAlgebra N], IsWStar M → IsWStar N →
      ∀ (ω : M → ℂ) (ϕ : N → ℂ) (f : M) (e : N),
      IsNormalState ω → IsNormalState ϕ → IsSupportOf ω f → IsSupportOf ϕ e →
      ∀ α : N →ₗ[ℂ] M, IsNUP α → IsStatePreserving α ϕ ω → IsCP α →
      (∀ ϕ₁ : N → ℂ, IsNormalPosFun ϕ₁ → FunLE ϕ₁ ϕ →
        ∃ ω₁ : M → ℂ, IsNormalPosFun ω₁ ∧ FunLE ω₁ ω ∧ ∀ y, ω₁ (α y) = ϕ₁ y) →
      (∃ β : M →ₗ[ℂ] N, IsNUP β ∧ IsCP β ∧ IsStatePreserving β ω ϕ ∧
        ∀ x ∈ corner e, cutDown e (β (α x)) = x) ∧
      (∀ x ∈ (fun x => cutDown f (α x)) '' corner e, ∀ y ∈ (fun x => cutDown f (α x)) '' corner e,
        x * y ∈ (fun x => cutDown f (α x)) '' corner e) ∧
      (∀ x ∈ corner e, ∀ y ∈ corner e,
        cutDown f (α (x * y)) = cutDown f (α x) * cutDown f (α y))) := by sorry

end SteeringCondExp
