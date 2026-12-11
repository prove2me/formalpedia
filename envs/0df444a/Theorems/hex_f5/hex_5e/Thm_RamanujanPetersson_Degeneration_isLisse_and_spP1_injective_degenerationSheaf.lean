-- Prove2me | Theorems.hex_f5.hex_5e.Thm_RamanujanPetersson_Degeneration_isLisse_and_spP1_injective_degenerationSheaf
-- name    : RamanujanPetersson.Degeneration.isLisse_and_spP1_injective_degenerationSheaf
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-11T16:49:00.918495+00:00
-- url     : https://prove2.me/theorems/f55e3f44-c8bf-588a-81a3-bfa4ef88c09d
-- title:
--   Katz's degeneration lemma: the sheaf R^1 pr_!(L_psi(sT^N) (x) pr^*F) is lisse on opens of G_m and its specialization at a boundary point injects into the inertia invariants
-- statement:
--   Let $\mathbb F_q$ be a finite field and $K$ an algebraically closed field that is algebraic over $\mathbb F_q$ (so $K = \overline{\mathbb F}_q$), with characteristic exponent $p$. Let $\ell$ be a prime invertible in $K$, $m \ge 0$, $\Lambda$ a finite Noetherian commutative ring with $\ell^m \Lambda = 0$, and $\psi : \mathbb F_q \to \Lambda$ an additive character (into the multiplicative monoid of $\Lambda$). For a global function $f$ on a $K$-scheme $X$ write $\mathcal L_\psi(f)$ for the Artin-Schreier sheaf of $\Lambda$-modules on $X_{\mathrm{et}}$ (the pull-back of the Artin-Schreier sheaf $\mathcal L_\psi$ along $f : X \to \mathbb A^1$).
--
--   Let $\mathcal F$ be a lisse étale sheaf of $\Lambda$-modules on the $T$-line $\mathbb A^1_K$ whose stalk at every closed point is a nonzero free $\Lambda$-module of finite rank. Fix $N, r \in \mathbb N$ and assume the fibrewise count: for every $a \in K^\times$,
--   $$H^1_c(\mathbb A^1_K, \mathcal F \otimes \mathcal L_\psi(aT^N)) \text{ is a free } \Lambda\text{-module of rank } r.$$
--   On the $s$-line $\mathbb A^1_K$ consider Katz's degeneration sheaf
--   $$H = R^1 \mathrm{pr}_{s!}\big(\mathcal L_\psi(sT^N) \otimes \mathrm{pr}_T^* \mathcal F\big),$$
--   where $\mathrm{pr}_T, \mathrm{pr}_s : \mathbb A^1_T \times \mathbb A^1_s \to \mathbb A^1$ are the projections and $R^1\mathrm{pr}_{s!}$ is formed with the compactification $\mathbb A^1 \subset \mathbb P^1$ of the first factor.
--
--   Let $U = \operatorname{Spec} A$ with $A$ an integrally closed domain with fraction field $F_K$, let $\iota : U \to \mathbb A^1_K$ (the $s$-line) and $j : U \to \mathbb P^1_K$ be open immersions such that the coordinate $s$ is a unit on $U$ (so $\iota(U) \subseteq \mathbb G_m$). Let $x \in \mathbb P^1_K$ be a closed point and $c_x : \mathbb A^1_K \to \mathbb P^1_K$ the standard affine chart of $\mathbb P^1_K$ containing $x$ (the chart at $0$ when $x$ lies in it, otherwise the chart at $\infty$), and assume that $j$ and $\iota$ are compatible through this chart: on the overlap $c_x^{-1}(j(U)) = \mathbb A^1_K \times_{\mathbb P^1_K} U$ the two projections satisfy $\mathrm{pr}_1 = \iota \circ \mathrm{pr}_2$. Let $\pi_1(U) = \operatorname{Gal}(F_K^{\mathrm{ur}}/F_K)$, where $F_K^{\mathrm{ur}}$ is the compositum of the finite Galois extensions of $F_K$ unramified at every prime of the integral closure of $A$, and let $I(x) \subseteq \pi_1(U)$ be the inertia group at $x$ (the inertia group of a prime of $F_K^{\mathrm{ur}}$ above the point $x_0 \in \mathbb A^1_K$ of the chart over $x$). Then:
--
--   1. $\iota^* H$ is lisse on $U$; and
--   2. the specialization map
--   $$\mathrm{sp}_x : H_{\bar x_0} \longrightarrow \big((\iota^* H)_{\bar\eta}\big)^{I(x)}$$
--   is injective. Here $H_{\bar x_0}$ is the stalk of $H$ at the geometric point over $x_0$, $(\iota^*H)_{\bar\eta}$ is the stalk at the geometric generic point of $U$ with its continuous $\pi_1(U)$-action (the monodromy representation of the lisse sheaf $\iota^*H$), and $\mathrm{sp}_x$ is the composite of the specialization map $H_{\bar x_0} \to H_{\bar\eta}$ of $H$ on the chart (the map from the stalk at a closed point to the generic stalk through the strict henselization) with the identification $H_{\bar\eta} \cong (\iota^*H)_{\bar\eta}$ of generic stalks given by the gluing isomorphism of $\iota^* H$ and $H$ on the overlap; its image lies in the $I(x)$-invariants.
--
--   For $U = \mathbb G_m$ and $x = 0$ this is Katz's degeneration lemma: $H$ is lisse on $\mathbb G_m$ and $H_0 = H^1_c(\mathbb A^1_K, \mathcal F) \hookrightarrow H_{\bar\eta}^{I(0)}$. The proof shows $H^0_c(\mathbb A^1_K, H) = 0$ (Fourier orthogonality on lines), deduces from the count that the stalks of $\iota^*H$ at closed points are free of rank $r$ so that $\iota^*H$ is lisse, and then uses that a sheaf on $\mathbb A^1_K$ with $H^0_c = 0$ has no sections supported at points, so its specialization maps are injective.
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_Degen_001`, whose import closure is a library of étale sheaf theory (compact support, proper base change, Artin-Schreier sheaves, fundamental groups of function fields) built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The objects are: `EtSh Λ X` = sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `A1 K` = `Spec (CommRingCat.of K[X])` (for $\mathcal F$ the variable `X` is $T$, for $H$ it is $s$); `P1 K` = `Proj` of `K[X₀, X₁]`; `A1.cpt K` = the compactification $\mathbb A^1_K \subset \mathbb P^1_K \to \operatorname{Spec} K$, `c.Hc Λ Set.univ G q` = $H^q_c$ (the $q$-th right derived functor of global sections applied to $i_* j_! G$ on $\mathbb P^1$), `c.baseChange g` = the base change of a compactification `c` along `g`, and `c.Rshriek Λ q` = `c.ext Λ ⋙ (push c.fbar Λ).rightDerived q` with `c.ext Λ = lsh c.j Λ ⋙ push c.i Λ` (`lsh` = the left adjoint $j_!$ of restriction along the open immersion, `push` = sheaf pushforward), so the right side of `hH` is $R^1\mathrm{pr}_{s!}$; `famFn K gS P₀ Q₁ Q₂ z₁ z₂` = the global function $P_0(T) + z_1 Q_1(T) + z_2 Q_2(T)$ on `pullback (A1.toSpecK K) gS`, here with $z_1 = s$ (`γA K[X] X`), i.e. the function $sT^N$; `famSh Fq K Λ ψ gS Fn M` = `Lpsi Fq Λ ψ _ (ιP Fq K gS) Fn ⊗ (pull (pullback.fst _ _) Λ).obj M`, i.e. $\mathcal L_\psi(f) \otimes \mathrm{pr}_T^*\mathcal F$; `Lpsi Fq Λ ψ X ι f` = the pullback of the universal Artin-Schreier sheaf along the classifying map of `f` (`ιA Fq K[X]` = the $\mathbb F_q$-algebra structure of $\Gamma(\mathbb A^1, \mathcal O)$, `γA K[X] P` = the polynomial `P` as a global function); `IsLisse Λ G` = `∀ x, ∃ (U : X.Etale) (v : U.left), U.hom v = x ∧ ∃ M : ModuleCat Λ, Module.Finite Λ M ∧ Nonempty ((pull U.hom Λ).obj G ≅ constSh Λ U.left M)`; `geomPtAt y` = the geometric point `Spec (SeparableClosure κ(y)) ⟶ X` over `y`, `(geomPtAt y).stalkF Λ` its stalk functor; ranks are `Nonempty (Module.Basis (Fin n) Λ _)`. On the curve side: `p1Chart K s` is the standard chart of `P1 K` whose image contains `s` (the chart at $0$ if it does, else the chart at $\infty$), and `hfs` is the compatibility $\mathrm{pr}_1 = \iota \circ \mathrm{pr}_2$ on `pullback (p1Chart K s) j`; `hX` says that $s$ (`γA K[X] X`) is a unit on $U$; `eDeg j s ι hfs Λ H` is the resulting gluing isomorphism `(res pullback.snd).obj ((pull ι Λ).obj H) ≅ (res pullback.fst).obj H` on the overlap (built from `pullCompIso`, `pullCongr` and `pullIsoRes`); `EtArithC2.spP1 FK j s hs H G hG e : stalk Λ H (p1Pt K s) →ₗ[Λ] invH (EssSurj.fibRep A FK G hG) (inertP1 FK j s)` is the specialization map $\mathrm{sp}_x$ above (`LinearMap.codRestrict` of the composite of `EtSpecial.spMap`, the stalk map of the specialization of geometric points from the closed point `p1Pt K s` of the chart to the geometric generic point, with the identification `genP1` of generic stalks given by `e`), where `p1Pt K s` is the point of the chart over `s`, `EssSurj.fibRep A FK G hG` is the monodromy representation of `Pi1 A FK` on the generic stalk of the lisse sheaf `G`, `Pi1 A FK = maxUnram A FK ≃ₐ[FK] maxUnram A FK` with `maxUnram A FK` the supremum in `IntermediateField FK (AlgebraicClosure FK)` of the finite Galois subextensions all of whose inertia groups at primes of the integral closure of `A` are `⊥`, `inertP1 FK j s` is the inertia subgroup (Mathlib's `Ideal.inertia`) at the prime over `s` of the pro-chart, and `invH ρ I` is the submodule of `I`-invariant vectors. The conclusion `∃ hG : IsLisse Λ ((pull ι Λ).obj H), Function.Injective (spP1 … hG …)` is (1) and (2) together (the codomain of `spP1` needs the lisse-ness proof; `IsLisse` is a `Prop`, so the choice of `hG` does not matter). `ExpChar K p` with `PerfectRing K p` fixes the characteristic exponent, `hl : (l : K) ≠ 0` says $\ell$ is invertible in $K$, and `hΛ` says $\ell^m = 0$ in $\Lambda$. The hypotheses are satisfiable: take $\mathcal F$ the constant sheaf $\Lambda = \mathbb Z/\ell$ with $\ell \equiv 1 \pmod p$, $\psi$ nontrivial and $p \nmid N$; then the count holds with $r = N - 1$ (classically $H^1_c(\mathbb A^1_K, \mathcal L_\psi(aT^N))$ is free of rank $N - 1$ for $a \ne 0$; the library proves the count in general from an arithmetic model with breaks at $\infty$ below $N$, `Degeneration.k7c_of_model`), $U = \operatorname{Spec} K[s]_s = \mathbb G_m$ with its two standard open immersions and $x = 0$ satisfy `hfs` (`Degeneration.fst_eq_snd_jA`) and `hX`; so the statement is not vacuous.
-- source:
--   N. M. Katz, On the monodromy groups attached to certain families of exponential sums, Duke Math. J. 54 (1987), no. 1, 41-56 (the degeneration lemma); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988); P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.8; SGA 4, Expose XVII

import Mathlib
import Definitions.hex_2b.hex_69.Def_RPLib_FX_Degen_001
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.PushBC
  RamanujanPetersson.EtPBC RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite
  RamanujanPetersson.Degeneration

theorem RamanujanPetersson.Degeneration.isLisse_and_spP1_injective_degenerationSheaf
    (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
    [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
    (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
    (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (F : EtSh Λ (A1 K)) (hFl : IsLisse Λ F)
    (hF : ∀ x : A1 K, IsClosed ({x} : Set (A1 K)) →
      ∃ n : ℕ, Nonempty (Module.Basis (Fin (n + 1)) Λ (((geomPtAt x).stalkF Λ).obj F)))
    (N r : ℕ)
    (hK : ∀ a : K, a ≠ 0 → Nonempty (Module.Basis (Fin r) Λ ((A1.cpt K).Hc Λ Set.univ
      (F ⊗ Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (C a * X ^ N))) 1)))
    (H : EtSh Λ (A1 K))
    (hH : H = (((A1.cpt K).baseChange (A1.toSpecK K)).Rshriek Λ 1).obj
      (famSh Fq K Λ ψ (A1.toSpecK K) (famFn K (A1.toSpecK K) 0 (X ^ N) 0 (γA K[X] X) 0) F))
    {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] (FK : Type) [Field FK] [Algebra A FK]
    [IsFractionRing A FK] (j : Spec (CommRingCat.of A) ⟶ P1 K) [IsOpenImmersion j]
    (ι : Spec (CommRingCat.of A) ⟶ A1 K) [IsOpenImmersion ι] (hX : IsUnit (ι.appTop.hom (γA K[X] X)))
    (s : P1 K) (hs : IsClosed ({s} : Set (P1 K)))
    (hfs : pullback.fst (p1Chart K s) j = pullback.snd (p1Chart K s) j ≫ ι) :
    ∃ hG : IsLisse Λ ((pull ι Λ).obj H),
      Function.Injective (RamanujanPetersson.EtArithC2.spP1 FK j s hs H ((pull ι Λ).obj H) hG
        (eDeg j s ι hfs Λ H)) := by
  sorry
