-- Prove2me | Theorems.hex_f8.hex_35.Thm_RamanujanPetersson_EtArithC2_exists_stalk_equiv_inertiaInvariants_frobenius
-- name    : RamanujanPetersson.EtArithC2.exists_stalk_equiv_inertiaInvariants_frobenius
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-16T01:11:58.699538+00:00
-- url     : https://prove2.me/theorems/f8350acf-5b4a-5518-bfdd-2cd12727e8cb
-- title:
--   At a puncture of $\mathbb P^1$ the stalk of the middle extension of a lisse sheaf is the space of inertia invariants of the generic stalk, compatibly with Frobenius
-- statement:
--   Let $k$ be an algebraically closed field, $A$ an integrally closed domain with fraction field $K$, and $j\colon U = \operatorname{Spec} A \hookrightarrow \mathbb P^1_k$ an open immersion. Let $s \in \mathbb P^1_k$ be a closed point (the case of interest is a puncture $s \notin j(U)$). Choose the standard affine chart $c\colon \mathbb A^1_k \hookrightarrow \mathbb P^1_k$ containing $s$, let $t \in \mathbb A^1_k$ be the point with $c(t) = s$, and let $V = \mathbb A^1_k \times_{\mathbb P^1_k} U$, an open subscheme of both $\mathbb A^1_k$ and $U$. Let $\Lambda$ be a commutative ring.
--
--   *Sheaves.* Let $G$ be a lisse étale sheaf of $\Lambda$-modules on $U$ (étale locally isomorphic to a constant sheaf with finitely generated value), let $H$ be any étale sheaf of $\Lambda$-modules on $\mathbb A^1_k$, and let $e\colon G|_V \cong H|_V$ be an isomorphism. By adjunction $e^{-1}\colon H|_V \to G|_V$ gives a map $u\colon H \to (V \to \mathbb A^1_k)_* (G|_V)$, whose target is $j_*G$ restricted to the chart. Assume that $u$ is bijective on the stalk at $\bar t$, that is, $H$ is the extension $j_*G$ near $s$.
--
--   *Inertia.* Let $K_U \subseteq \bar K$ be the compositum of the finite Galois extensions $L/K$ inside an algebraic closure in which every prime of the integral closure of $A$ in $L$ has trivial inertia group, and $\pi_1(U) = \operatorname{Gal}(K_U/K)$, which acts on the generic stalk $G_{\bar\eta}$ because $G$ is lisse. The chart coordinate at $s$ gives a ring map $k[X] \to K$; let $C$ be the integral closure of $k[X]$ in $K_U$, $P_s \subset C$ a prime over $t$, and
--   $$I_s = \{\gamma \in \pi_1(U) : \gamma(b) - b \in P_s \text{ for all } b \in C\}$$
--   the inertia group at $s$. Let $\operatorname{sp}\colon H_{\bar t} \to H_{\bar\eta}$ be the specialization map to the generic stalk, and $\gamma_e\colon H_{\bar\eta} \cong G_{\bar\eta}$ the isomorphism of generic stalks induced by $e$. It is equivariant for an isomorphism $\theta_s$ from the absolute Galois group $\operatorname{Gal}_{\mathbb A^1}$ of the function field of $\mathbb A^1_k$ to that of $U$.
--
--   *Weil structure.* Let $\tau_A$ be a ring automorphism of $k[X]$ and $\tau_k$ one of $k$ (in the applications $k = \bar{\mathbb F}_q$, $\tau_k$ is $z \mapsto z^q$ and $\tau_A$ acts by $\tau_k$ on coefficients), let $\sigma = \operatorname{Spec}(\tau_A)$, an automorphism of $\mathbb A^1_k$, and let $\varphi_H\colon \sigma^* H \cong H$ be an isomorphism. Let $K_0$ be a fraction field of $k[X]$, $\tau_K$ the automorphism of $K_0$ extending $\tau_A$, and $s_0$ an automorphism extending $\tau_K$ to the maximal extension of $K_0$ unramified over $k[X]$; let $\tilde s$ be the library's chosen extension of $s_0$ to a separable closure $\Omega$. Through $\tilde s$, the map $\varphi_H$ induces a $\Lambda$-linear automorphism $\Phi_H$ of $H_{\bar\eta}$. Put $\Phi = \gamma_e \circ \Phi_H \circ \gamma_e^{-1}$, an automorphism of $G_{\bar\eta}$.
--
--   *Frobenius at the point.* For a morphism $y\colon \operatorname{Spec} k \to \mathbb A^1_k$ let $\operatorname{mv}(y) = \sigma^{-1} \circ y \circ \operatorname{Spec}(\tau_k)$. Let $r \ge 0$ and let $x\colon \operatorname{Spec} k \to \mathbb A^1_k$ be a point with image $t$ and $\operatorname{mv}^r(x) = x$ (in the applications: $x$ is defined over $\mathbb F_{q^r}$). Write $x_i = \operatorname{mv}^i(x)$ and assume that the image $t_i$ of each $x_i$ is a closed point and that $k$ is separable over its residue field through $x_i$ (both hold for $k$-rational points). The composite of the $r$ stalk transports $H_{x_i} \to (\sigma^* H)_{x_{i+1}} \xrightarrow{\varphi_H} H_{x_{i+1}}$ is a $\Lambda$-linear automorphism $\operatorname{Frob}_x$ of $H_x$, the arithmetic Frobenius of $H$ at $x$.
--
--   **Theorem.** There is a $\Lambda$-linear isomorphism
--   $$E\colon H_x \xrightarrow{\ \sim\ } (G_{\bar\eta})^{I_s},$$
--   given by $E(y) = \gamma_e(\operatorname{sp}(\kappa(y)))$, where $\kappa\colon H_x \cong H_{\bar t}$ is the canonical isomorphism, and there are $g_0, g_1, \ldots \in \operatorname{Gal}_{\mathbb A^1}$ such that
--
--   1. for every $i < r$ the automorphism $\tilde s \circ g_i$ of $\Omega$ carries the chosen prime $\mathfrak P_{t_i}$ of the integral closure of $k[X]$ in $\Omega$ lying over $t_i$ onto the chosen prime $\mathfrak P_{t_{i+1}}$ over $t_{i+1}$ (so each $\tilde s g_i$ is a Frobenius element for the step $x_i \to x_{i+1}$);
--   2. for every $y \in H_x$,
--   $$E(\operatorname{Frob}_x y) = \big(\Phi\, \rho_G(\theta_s(g_{r-1}))\big) \circ \cdots \circ \big(\Phi\, \rho_G(\theta_s(g_0))\big)\,(E(y)) \quad \text{in } G_{\bar\eta},$$
--   where $\rho_G$ is the Galois action on $G_{\bar\eta}$.
--
--   In words: at a puncture of the curve, the stalk of the middle extension is the space of inertia invariants of the generic stalk, through the specialization map, and the Frobenius at the point becomes the Frobenius element of the arithmetic monodromy acting on the inertia invariants.
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_EtArithC2_014`, whose import closure is a library of étale sheaf theory and Galois theory of function fields built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). `P1 k` is `Proj` of `MvPolynomial (Fin 2) k` and `A1 k = Spec k[X]`; `p1Chart k s` is one of the two standard charts whose image contains `s` ($= c$), and `p1Pt k s` is the point over `s` ($= t$). `EtSh Λ X` = sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `res f Λ`, `push f Λ`, `pull f Λ` are restriction along an étale map, direct image and pull-back, and `resAdj f Λ : res f Λ ⊣ push f Λ`; $V$ is `pullback (p1Chart k s) j` with projections `pullback.fst` (to $\mathbb A^1_k$) and `pullback.snd` (to $U$). The hypothesis `hu` says that $u$, the adjunct of `e.inv`, is bijective on the stalk at `geomPtAt (p1Pt k s)` (the geometric point given by a separable closure of the residue field). `stalk Λ F x = ((geomPtAt x).stalkF Λ).obj F`; `EtArithA.kPt x` is the geometric point $\operatorname{Spec} k \to \mathbb A^1_k$ itself; `GenBr.genPt R` is the generic point of `Spec R`; `Gal x` is the group of automorphisms of the separable closure of the residue field at `x`, and `galRep Λ F x` its action on the stalk. `maxUnram A K` is the supremum of the finite Galois subextensions of `AlgebraicClosure K` all of whose inertia groups over `A` are `⊥`; `EssSurj.fibRep A K G hG` is the representation of `Pi1 A K = maxUnram A K ≃ₐ[K] maxUnram A K` on the generic stalk (the Galois action factors through it, `fibRep_genToPi1`); `inertP1 K j s` $= I_s$ is Mathlib's `Ideal.inertia` of the prime `chartPrime` ($= P_s$) of `integralClosure k[X] (maxUnram A K)`; `invH ρ I` is the submodule of `I`-invariant vectors. `genP1 j s H G e` $= \gamma_e$, `GenTr.thetaP1 j s` $= \theta_s$ (compatibility: `genP1_galRep`), `EtSpecial.spMap` $= \operatorname{sp}$, `kSt` $= \kappa$. `EtArithA.specAut τ` = `Spec.map τ` as an isomorphism and `EtArithA.sigK τk = specAut τk`; `movePt e σ x = e.hom ≫ x ≫ σ.inv`, `orbitPt e σ x i` is its `i`-th iterate, `IsPtOver e σ r x` says that `x` is periodic with period `r`, `ptCtr x` is the image point, `PtSep x` is separability of $k$ over the residue field of the image point. `arithPtL τk σ ⟨H, φH⟩ r x hP` $= \operatorname{Frob}_x$. `EtArithB1.StepCond … x g i` is condition 1: `b ∈ 𝔓_(t_i) ↔ g_i b ∈ s̃⁻¹(𝔓_(t_(i+1)))`, with `GenPt.PP` the chosen primes. `frobGen j s H G e K₀ τA s₀ τK hs₀ hτ φH` $= \Phi$, and `EtArithB1.wordL f r = f (r-1) * ⋯ * f 0` in `Module.End Λ`. The theorem is more general than its main application ($k = \bar{\mathbb F}_q$, $U = \mathbb A^1 \setminus Z(g)$, $G$ a lisse Weil sheaf): no hypothesis relates $\tau_k$ or $\tau_A$ to a Frobenius map, $\Lambda$ is any commutative ring, and $s$ may also lie in $j(U)$ (then $I_s$ is trivial). The hypotheses are satisfiable: for every lisse $G$ the sheaf $H = (V \to \mathbb A^1_k)_*(G|_V)$ with the canonical $e$ satisfies `hu`; with $G$ a constant sheaf on $U = \mathbb A^1_k \setminus \{0\}$, $s = 0$, $\tau_A$ the coefficientwise Frobenius, $x$ the origin and $r = 1$ all hypotheses hold, so the statement is not vacuous.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.8 and 1.10; SGA 4, Exposé VIII; SGA 7 I, Exposé I; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988), Chapters 2 and 7; J. S. Milne, Étale Cohomology, Princeton (1980), II.3 and V.2

import Mathlib
import Definitions.hex_c2.hex_b1.Def_RPLib_FX_EtArithC2_014
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.PushBC
  RamanujanPetersson.EtCompact.Inert RamanujanPetersson.EtArithP RamanujanPetersson.EtArithC2

theorem RamanujanPetersson.EtArithC2.exists_stalk_equiv_inertiaInvariants_frobenius
    {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    (K : Type) [Field K] [Algebra A K] [IsFractionRing A K]
    (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))
    {Λ : Type} [CommRing Λ] (H : EtSh Λ (A1 k)) (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)
    (e : (res (pullback.snd (p1Chart k s) j) Λ).obj G ≅ (res (pullback.fst (p1Chart k s) j) Λ).obj H)
    (hu : Function.Bijective (((geomPtAt (p1Pt k s)).stalkF Λ).map
      (((resAdj (pullback.fst (p1Chart k s) j) Λ).homEquiv H
        ((res (pullback.snd (p1Chart k s) j) Λ).obj G)) e.inv)).hom)
    (K₀ : Type) [Field K₀] [Algebra k[X] K₀] [IsFractionRing k[X] K₀]
    (τA : k[X] ≃+* k[X]) (τK : K₀ ≃+* K₀)
    (s₀ : RamanujanPetersson.maxUnram k[X] K₀ ≃+* RamanujanPetersson.maxUnram k[X] K₀)
    (hs₀ : ∀ c : K₀, s₀ (algebraMap K₀ (RamanujanPetersson.maxUnram k[X] K₀) c) =
      algebraMap K₀ (RamanujanPetersson.maxUnram k[X] K₀) (τK c))
    (hτ : ∀ a : k[X], τK (algebraMap k[X] K₀ a) = algebraMap k[X] K₀ (τA a))
    (τk : k ≃+* k) (φH : (pull (RamanujanPetersson.EtArithA.specAut τA).hom Λ).obj H ≅ H)
    (r : ℕ) (x : Spec (CommRingCat.of k) ⟶ A1 k)
    (hP : IsPtOver (RamanujanPetersson.EtArithA.sigK τk) (RamanujanPetersson.EtArithA.specAut τA) r x)
    (hS : ∀ i, PtSep (orbitPt (RamanujanPetersson.EtArithA.sigK τk) (RamanujanPetersson.EtArithA.specAut τA) x i))
    (hC : ∀ i, IsClosed ({ptCtr (orbitPt (RamanujanPetersson.EtArithA.sigK τk)
      (RamanujanPetersson.EtArithA.specAut τA) x i)} : Set (A1 k)))
    (hxs : ptCtr x = p1Pt k s) :
    ∃ E : ((RamanujanPetersson.EtArithA.kPt x).stalkF Λ).obj H ≃ₗ[Λ]
        RamanujanPetersson.EtCompact.GenTr.invH (EssSurj.fibRep A K G hG) (inertP1 K j s),
      (∀ y, (E y : stalk Λ G (GenBr.genPt A)) =
        (genP1 j s H G e).hom.hom ((RamanujanPetersson.EtSpecial.spMap k k[X] (p1Pt k s)
          (isClosed_p1Pt k s hs) H).hom ((kSt s H x (hS 0) hxs).hom.hom y))) ∧
      ∃ g : ℕ → Gal (GenBr.genPt k[X]),
        (∀ i < r, RamanujanPetersson.EtArithB1.StepCond k k[X] K₀ τA s₀ τK hs₀ hτ τk x g i) ∧
        ∀ y, (E (arithPtL τk (RamanujanPetersson.EtArithA.specAut τA) ⟨H, φH⟩ r x hP y) :
            stalk Λ G (GenBr.genPt A)) =
          RamanujanPetersson.EtArithB1.wordL (fun i =>
            frobGen j s H G e K₀ τA s₀ τK hs₀ hτ φH ∘ₗ
              galRep Λ G (GenBr.genPt A) (RamanujanPetersson.EtCompact.GenTr.thetaP1 j s (g i))) r (E y) := by
  sorry
