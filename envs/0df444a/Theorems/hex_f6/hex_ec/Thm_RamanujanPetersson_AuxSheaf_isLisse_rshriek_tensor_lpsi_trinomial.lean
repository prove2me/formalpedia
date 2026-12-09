-- Prove2me | Theorems.hex_f6.hex_ec.Thm_RamanujanPetersson_AuxSheaf_isLisse_rshriek_tensor_lpsi_trinomial
-- name    : RamanujanPetersson.AuxSheaf.isLisse_rshriek_tensor_lpsi_trinomial
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-09T17:35:30.437242+00:00
-- url     : https://prove2.me/theorems/f6ec17d6-3904-52e3-b3c4-3abfb5594d36
-- title:
--   Katz's auxiliary sheaf on the affine plane: $R^1\mathrm{pr}_!(\mathcal{F} \otimes \mathcal{L}_\psi(T^N + z_0T + z_1T^e))$ is lisse of rank $r(N-1)$; the other $R^q$ vanish
-- statement:
--   Let $\mathbb{F}_q$ be a finite field of characteristic $p$, $K$ an algebraically closed field that is algebraic over $\mathbb{F}_q$ (an algebraic closure of $\mathbb{F}_q$), $\ell$ a prime with $\ell \ne 0$ in $K$, and $\Lambda$ a finite local ring whose maximal ideal is principal, $\mathfrak{m}_\Lambda = (\lambda)$, with $\ell^m = 0$ in $\Lambda$ for some $m$. Let $\psi\colon (\mathbb{F}_q, +) \to (\Lambda, \cdot)$ be an additive character such that $\psi(a) - 1$ is a unit of $\Lambda$ for some $a \in \mathbb{F}_q$. Let $N, e$ be natural numbers with $1 < N$, $e < N$ and $p \nmid N$.
--
--   Let $\mathcal{F}$ be a lisse sheaf of $\Lambda$-modules on the small étale site of $\mathbb{A}^1_K = \operatorname{Spec} K[T]$ (every point has an étale neighbourhood on which $\mathcal{F}$ is isomorphic to the constant sheaf of a finitely generated $\Lambda$-module). Let $\bar\eta$ be the geometric generic point given by a separable closure of $K(T)$, and $\mathcal{F}_{\bar\eta}$ the generic stalk. Assume:
--
--   * (ranks) $\mathcal{F}_{\bar\eta}$ is a free $\Lambda$-module of rank $r$, and for every closed point $x$ of $\mathbb{A}^1_K$ the stalk of $\mathcal{F}$ at the geometric point over $x$ is a free $\Lambda$-module of finite positive rank;
--   * (breaks at $\infty$ below $N$) on the chart $\operatorname{Spec} K[Y]$, $Y = 1/T$, of $\mathbb{P}^1_K$ at $\infty$ (whose generic Galois group is identified with that of $\mathbb{A}^1_K$ through their overlap), let $\Omega$ be a separable closure of $K(Y)$; for every prime $Q$ of the integral closure of $K[Y]$ in $\Omega$ lying over $\infty = \{Y = 0\}$ there is a finite Galois extension $L_0 \subseteq \Omega$ of $K(Y)$ such that every element $\sigma$ of the generic Galois group whose restriction to $L_0$ lies in the image in $\operatorname{Gal}(L_0/K(Y))$ of the upper-numbering ramification group $I^N$ of the inertia group $I$ of $Q \cap L_0$ (Serre's numbering for the valuation of $Q \cap L_0$) acts trivially on $\mathcal{F}_{\bar\eta}$;
--   * (arithmetic model) let $\rho_{\mathcal{F}}\colon \pi_1(\mathbb{A}^1_K) \to \operatorname{GL}_\Lambda(\mathcal{F}_{\bar\eta})$ be the monodromy representation, where $\pi_1(\mathbb{A}^1_K)$ is the Galois group over $K(T)$ of the maximal extension of $K(T)$ (in an algebraic closure) unramified over $K[T]$. For every finite field $k'$ with $\mathbb{F}_q \subseteq k' \subseteq K$ there are a finite Galois extension $M_1$ of $k'(T)$ inside the maximal extension of $k'(T)$ unramified over $k'[T]$ and a representation $\rho$ of $\operatorname{Gal}(M_1/k'(T))$ on $\mathcal{F}_{\bar\eta}$ such that $\rho_{\mathcal{F}}(\sigma) = \rho(\varphi(\sigma)|_{M_1})$ for all $\sigma$, where $\varphi\colon \pi_1(\mathbb{A}^1_K) \to \pi_1(\mathbb{A}^1_{k'})$ is the natural map (the identification of $\pi_1(\mathbb{A}^1_K)$ with the geometric fundamental group of $\mathbb{A}^1_{k'}$, followed by the inclusion), and such that for every place $P$ of $M_1$ over $\infty$ the upper-numbering ramification group $I_P^N$ of the inertia group at $P$ acts trivially through $\rho$.
--
--   Let $\mathbb{A}^2_K = \operatorname{Spec} K[z_0, z_1]$, on $\mathbb{A}^1_K \times_K \mathbb{A}^2_K$ let $\mathcal{L}_\psi(f)$ be the Artin-Schreier sheaf of the function $f = T^N + z_0 T + z_1 T^e$ (the pullback, along the map to $\mathbb{A}^1_{\mathbb{F}_q}$ classifying $f$, of the sheaf attached to the Artin-Schreier covering $y \mapsto y^q - y$ of $\mathbb{A}^1_{\mathbb{F}_q}$, with Galois group $\mathbb{F}_q$, and the character $\psi^{-1}$), let $\mathrm{pr}_T$ and $\mathrm{pr}\colon \mathbb{A}^1_K \times_K \mathbb{A}^2_K \to \mathbb{A}^2_K$ be the two projections and, for $q \ge 0$, let Katz's auxiliary sheaves be $G_q = R^q\mathrm{pr}_!\,(\mathcal{L}_\psi(f) \otimes \mathrm{pr}_T^*\mathcal{F})$, computed with the compactification $\mathbb{A}^1 \times \mathbb{A}^2 \subset \mathbb{P}^1 \times \mathbb{A}^2 \to \mathbb{A}^2$: $G_q = R^q\overline{\mathrm{pr}}_*(j_!(\cdot))$ for the open immersion $j$ and the projection $\overline{\mathrm{pr}}\colon \mathbb{P}^1_K \times_K \mathbb{A}^2_K \to \mathbb{A}^2_K$. Then
--
--   1. $G_1$ is lisse on $\mathbb{A}^2_K$;
--   2. for every closed point $y$ of $\mathbb{A}^2_K$, the stalk of $G_1$ at the geometric point over $y$ is a free $\Lambda$-module of rank $r(N - 1)$;
--   3. $G_0 = 0$ and $G_2 = 0$;
--   4. $G_q = 0$ for every $q \ge 3$.
--
--   (Fibrewise, at $(z_0, z_1) = (a, b)$, this is $H^i_c(\mathbb{A}^1_K, \mathcal{F} \otimes \mathcal{L}_\psi(T^N + aT + bT^e)) = 0$ for $i \ne 1$ and $\operatorname{rank} H^1_c = r(N - 1)$, by the Grothendieck-Ogg-Shafarevich formula: all $\infty$-breaks of $\mathcal{F} \otimes \mathcal{L}_\psi$ equal $N$. The case $\mathcal{F} = \Lambda$, $r = 1$, is the lisseness of the family $R^1\mathrm{pr}_!\mathcal{L}_\psi(f)$ of rank $N - 1$.)
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_AuxSheaf_027`, whose import closure is a library of étale sheaf theory on schemes, curves, fundamental groups and ramification groups built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The family $(G_q)_q$ is given as `G : ℕ → EtSh Λ (AnP K 2)` with the defining equation `hG`. The objects are: `EtSh Λ X` = sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `A1 K` = `Spec (CommRingCat.of K[X])` (the variable `X` is $T$ above); `AnP K 2` = `Spec (CommRingCat.of (MvPolynomial (Fin 2) K))` with structure map `AnP.toSpecK K 2`; `zc K i` = the coordinate `MvPolynomial.X i` as a global section; `A1.cpt K` = the compactification $\mathbb{A}^1_K \subset \mathbb{P}^1_K \to \operatorname{Spec} K$ (open immersion `j` = the standard chart of `P1 K` = `Proj K[X₀, X₁]`, closed immersion `i` = the identity, proper map `fbar : P1 K ⟶ Spec K`); `c.baseChange g` = the base change of a compactification `c` along `g`; `c.Rshriek Λ q` = `c.ext Λ ⋙ (push c.fbar Λ).rightDerived q` with `c.ext Λ = lsh c.j Λ ⋙ push c.i Λ` (`lsh` = the left adjoint $j_!$ of restriction along the open immersion, `push` = sheaf pushforward); `famFn K gS P₀ Q₁ Q₂ z₁ z₂` = the global function $P_0(T) + z_1 Q_1(T) + z_2 Q_2(T)$ on `pullback (A1.toSpecK K) gS`; `famSh Fq K Λ ψ gS Fn M` = `Lpsi Fq Λ ψ _ (ιP Fq K gS) Fn ⊗ (pull (pullback.fst _ _) Λ).obj M`, here with `M = F`, i.e. $\mathcal{L}_\psi(f) \otimes \mathrm{pr}_T^*\mathcal{F}$; `Lpsi Fq Λ ψ X ι f` = the pullback of the universal Artin-Schreier sheaf along the classifying map of `f`; `IsLisse Λ G` = `∀ x, ∃ (U : X.Etale) (v : U.left), U.hom v = x ∧ ∃ M : ModuleCat Λ, Module.Finite Λ M ∧ Nonempty ((pull U.hom Λ).obj G ≅ constSh Λ U.left M)`; `geomPtAt y` = the geometric point `Spec (SeparableClosure κ(y)) ⟶ X` over `y`, `(geomPtAt y).stalkF Λ` its stalk functor; `stalk Λ F (GenBr.genPt K[X])` = the stalk at the geometric generic point (separable closure of the residue field of the generic point); ranks are `Nonempty (Module.Basis (Fin n) Λ _)`; `IsZero` is the zero object of the category of sheaves. `UpperTriv K F N` is the break hypothesis: for every prime `Q` of `integralClosure K[X] (GenPt.genS K[X]).Ω` (here `K[X]` is the chart at $\infty$, coordinate $Y$, and `(GenPt.genS A).Ω` a separable closure of the fraction field) with `OverInf K Q` (`Q` lies over `tInf K`, the point $\infty$), there is `L0 : FiniteGaloisIntermediateField (κ0 K[X]) _` such that every `x` with `AbsWild.rst L0 (AbsWild.conjK K[X] x)` in the image of `(locData ..).ramFn.upper N` (the upper-numbering subgroup of the inertia group of `Q ∩ L0`) satisfies `galRep Λ F (GenBr.genPt K[X]) (thInf K x) = 1` (`galRep` = the Galois action on the stalk, `thInf` = the identification of the generic Galois groups of the two charts). `EssSurj.fibRep K[X] (FractionRing K[X]) F hFl` is $\rho_{\mathcal{F}}$, the action of `Pi1 K[X] (FractionRing K[X])` = `maxUnram ≃ₐ maxUnram` (Galois group of the maximal subextension of the algebraic closure unramified over `K[X]`) on the generic stalk, through which `galRep` factors. `ModelRep p k' K FK ρW N` = `∃ M1 (finite Galois over RatFunc k', M1 ∈ unramSet (Rfin k' _) _, M1 ≤ maxUnram (Rfin k' _) _) (ρ : Representation Λ (M1 ≃ₐ[RatFunc k'] M1) W), (∀ P : HeightOneSpectrum (infChart k' M1), ∀ σ ∈ (infRamFn P).upper N, ρ σ.1 = 1) ∧ ∀ σ, ρW σ = ρ (resPt _ _ h1 (phiG p k' K FK σ))`, where `Rfin k' (RatFunc k')` = $k'[T]$, `infChart k' M1` = the integral closure in `M1` of the valuation ring of $\infty$, `infRamFn P` the ramification function of the inertia group at `P`, `resPt` restriction to `M1`, and `phiG` = $\varphi$; it is required for every finite field `k'` with `[CharP k' p]`, `[Algebra Fq k']`, `[Algebra k' K]`, `[IsScalarTower Fq k' K]`. The statement is not vacuous: e.g. $\mathbb{F}_q = \mathbb{F}_2$, $K = \overline{\mathbb{F}}_2$, $p = 2$, $\ell = 3$, $\Lambda = \mathbb{Z}/3$, $m = 1$, $\lambda = 0$, $\psi(1) = -1$, $N = 3$, $e = 2$ and $\mathcal{F}$ the constant sheaf $\Lambda$ with $r = 1$ (trivial monodromy: every inertia condition holds and $M_1 = k'(T)$ with $\rho$ trivial is a model) satisfy all hypotheses, and `hG` determines `G`.
-- source:
--   N. Katz, Sommes exponentielles (Astérisque 79), and Gauss Sums, Kloosterman Sums, and Monodromy Groups (Ann. of Math. Studies 116), Ch. 2 (Swan conductors, Grothendieck-Ogg-Shafarevich); P. Deligne, SGA 4 1/2, Sommes trigonométriques; lemmas K4/K6 (auxiliary sheaf) of the Ramanujan-Petersson formalization

import Mathlib
import Definitions.hex_71.hex_1f.Def_RPLib_FX_AuxSheaf_027

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtFinite RamanujanPetersson.EtOrth
  RamanujanPetersson.Lisse2D RamanujanPetersson.EtH2W RamanujanPetersson.AuxSheaf

theorem RamanujanPetersson.AuxSheaf.isLisse_rshriek_tensor_lpsi_trinomial
    (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
    [Algebra.IsAlgebraic Fq K] (p : ℕ) [Fact p.Prime] [CharP Fq p]
    (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [Finite Λ]
    (l : ℕ) (hl : l.Prime) (hlK : (l : K) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (lam : Λ) (hlam : IsLocalRing.maximalIdeal Λ = Ideal.span {lam})
    (ψ : AddChar Fq Λ) (hψ : ∃ a, IsUnit (ψ a - 1))
    (N e : ℕ) (hN : 1 < N) (he : e < N) (hpN : ¬ p ∣ N)
    (F : EtSh Λ (A1 K)) (hFl : IsLisse Λ F) (r : ℕ)
    (hFη : Nonempty (Module.Basis (Fin r) Λ (stalk Λ F (GenBr.genPt K[X]))))
    (hF : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
      ∃ s : ℕ, Nonempty (Module.Basis (Fin (s + 1)) Λ (((geomPtAt x).stalkF Λ).obj F)))
    (hFb : UpperTriv K F (N : ℚ))
    (hmod : ∀ (k' : Type) [Field k'] [Fintype k'] [CharP k' p] [DecidableEq (RatFunc k')] [Algebra Fq k']
      [Algebra k' K] [IsScalarTower Fq k' K] [Algebra.IsAlgebraic k' K],
      ModelRep p k' K (FractionRing K[X]) (EssSurj.fibRep K[X] (FractionRing K[X]) F hFl) N)
    (G : ℕ → EtSh Λ (AnP K 2))
    (hG : ∀ q, G q = (((A1.cpt K).baseChange (AnP.toSpecK K 2)).Rshriek Λ q).obj
      (famSh Fq K Λ ψ (AnP.toSpecK K 2) (famFn K (AnP.toSpecK K 2) (X ^ N) X (X ^ e) (zc K 0) (zc K 1)) F)) :
    IsLisse Λ (G 1) ∧
      (∀ y : AnP K 2, IsClosed ({y} : Set (AnP K 2)) →
        Nonempty (Module.Basis (Fin (r * (N - 1))) Λ (((geomPtAt y).stalkF Λ).obj (G 1)))) ∧
      IsZero (G 0) ∧ IsZero (G 2) ∧ ∀ q : ℕ, 3 ≤ q → IsZero (G q) := by
  sorry
