-- Prove2me | Theorems.hex_e6.hex_ed.Thm_RamanujanPetersson_EtCupA_relative_cupPairing_stalk
-- name    : RamanujanPetersson.EtCupA.relative_cupPairing_stalk
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-13T10:23:32.184406+00:00
-- url     : https://prove2.me/theorems/e6ed0cd5-6cd7-5b8d-8865-d87d2541b4ee
-- title:
--   The cup pairing R^1 f_! F x R^1 f_! F^dual -> Lambda(-1) of a relative open curve restricts at a rational point to the cup pairing on H^1_c of the fibre
-- statement:
--   Let $K$ be an algebraically closed field of characteristic exponent $p$, $\ell$ a prime invertible in $K$, $m \ge 0$, and $\Lambda$ a finite commutative ring killed by $\ell^m$. Let $S$ be a Noetherian scheme locally of finite type over $K$, let $\iota : U \hookrightarrow \mathbb A^1_S = \mathbb A^1_K \times_K S$ be an open subscheme, and let $f : U \to S$ be the projection, a relative open curve. For an étale sheaf $F$ of $\Lambda$-modules on $U$ write $F^\vee = \mathcal Hom(F, \Lambda)$, and let $R^q f_! F$ be the higher direct images with compact support, computed from the compactification $U \subset \mathbb P^1_S$. For every scheme $X$ over $K$ let $\Lambda(n)$ be the Tate twists for $\mu_{\ell^m}$ (constant sheaves, as $K$ contains the roots of unity).
--
--   Let $F$ be a lisse sheaf on $U$: étale locally constant with finitely generated projective values. Assume
--
--   1. $R^q f_! F = 0$ for all $q \ne 1$,
--   2. the stalks of $R^1 f_! F$ at the closed points of $S$ are finitely generated free $\Lambda$-modules, and
--   3. the stalks of $F^\vee$ at the closed points of $U$ are finitely generated free $\Lambda$-modules.
--
--   Then the **relative cup product pairing**
--   $$\langle\ ,\ \rangle_F : R^1 f_! F \otimes_\Lambda R^1 f_!(F^\vee) \longrightarrow \Lambda(-1)$$
--   on $S$ is defined as the composite
--   $$R^1 f_! F \otimes R^1 f_!(F^\vee) \xrightarrow{\ \sim\ } R^2 (f \times_S f)_!(F \boxtimes F^\vee) \xrightarrow{\ \Delta^*\ } R^2 f_!(F \otimes F^\vee) \xrightarrow{\ \mathrm{ev}\ } R^2 f_! \Lambda \xrightarrow{\ \mathrm{tr}\ } \Lambda(-1)$$
--   of the Künneth isomorphism (available by 1-3), the restriction to the diagonal $\Delta : U \to U \times_S U$, the evaluation $F \otimes F^\vee \to \Lambda$ and the trace map of the relative curve $f$. The same construction for $\mathbb A^1_K \to \operatorname{Spec} K$ and a sheaf $M$ on $\mathbb A^1_K$ with the analogous properties gives the **absolute cup product pairing**
--   $$\langle\ ,\ \rangle_M : H^1_c(\mathbb A^1_K, M) \otimes_\Lambda H^1_c(\mathbb A^1_K, M^\vee) \longrightarrow \Lambda(-1) .$$
--
--   Let $\sigma : \operatorname{Spec} K \to S$ be a $K$-rational point over which the fibre of $f$ is the whole affine line, that is, the section $\mathbb A^1_K \to \mathbb A^1_S$, $x \mapsto (x, \sigma)$, factors as $\iota \circ k$ with $k : \mathbb A^1_K \to U$. Put $M = k^* F$. **Then:**
--
--   (a) the base change maps $\sigma^* R^1 f_! F \to H^1_c(\mathbb A^1_K, M)$ and $\sigma^* R^1 f_!(F^\vee) \to H^1_c(\mathbb A^1_K, k^*(F^\vee))$ are isomorphisms, and so is the canonical map $k^*(F^\vee) \to (k^* F)^\vee = M^\vee$;
--
--   (b) $M$ satisfies the assumptions again: $H^q_c(\mathbb A^1_K, M) = 0$ for $q \ne 1$, $H^1_c(\mathbb A^1_K, M)$ is a finitely generated free $\Lambda$-module, and $M^\vee$ has finitely generated free stalks at the closed points, so that $\langle\ ,\ \rangle_M$ is defined;
--
--   (c) through the isomorphisms of (a), the fibre at $\sigma$ of the relative pairing is the absolute pairing: the square
--   $$\begin{array}{ccc}
--   \sigma^*\big(R^1 f_! F \otimes R^1 f_!(F^\vee)\big) & \xrightarrow{\ \sigma^*\langle\ ,\ \rangle_F\ } & \sigma^* \Lambda(-1) \\
--   \downarrow & & \downarrow{\scriptstyle\wr} \\
--   H^1_c(\mathbb A^1_K, M) \otimes H^1_c(\mathbb A^1_K, M^\vee) & \xrightarrow{\ \langle\ ,\ \rangle_M\ } & \Lambda(-1)
--   \end{array}$$
--   commutes, where the left arrow is the canonical map $\sigma^*(A \otimes B) \to \sigma^* A \otimes \sigma^* B$ followed by the tensor product of the isomorphisms $\sigma^* R^1 f_! F \cong H^1_c(\mathbb A^1_K, M)$ and $\sigma^* R^1 f_!(F^\vee) \cong H^1_c(\mathbb A^1_K, M^\vee)$ of (a).
--
--   (This is the compatibility of the cup product, the Künneth isomorphism and the trace map with base change, SGA 4, Exposé XVII and XVIII, in the case of a relative open curve in $\mathbb A^1_S$. It is the step that reduces statements on the duality of $R^1 f_! F$ and $R^1 f_!(F^\vee)$, for example for Fourier transforms of lisse sheaves on the affine line, where $R^1 f_!$ is the only nonzero direct image, to the cohomology of a single curve.)
--
--   **Formalization Note**: The statement imports the published Definitions file `Definitions.Def_RPLib_FX_EtCupA_064`, whose import closure is a library of étale sheaf theory (compact support, proper base change, the Künneth isomorphism, Tate twists and the trace of relative affine lines, the cup pairing) built on Mathlib (all definitions and proofs are sorry-free and use only the standard axioms). The objects are: `EtSh Λ X` = sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`, with its tensor product `⊗`; `pull f Λ` and `push f Λ` = the inverse and direct image functors, `homSh F G` = the internal Hom, `unitSh Λ X` = the constant sheaf $\Lambda$, and `dualSh F = homSh F (unitSh Λ X)` = $F^\vee$; `A1 K = Spec (CommRingCat.of K[X])` with structure map `A1.toSpecK K`, so `pullback (A1.toSpecK K) gS` is $\mathbb A^1_S$ and `ι ≫ pullback.snd (A1.toSpecK K) gS` is $f : U \to S$. `A1.cpt K` = the compactification $\mathbb A^1_K \subset \mathbb P^1_K \to \operatorname{Spec} K$, `cU K gS ι` = the compactification $U \to \mathbb A^1_S \subset \mathbb P^1_S \to S$ of $f$, and for a compactification `c` the functor `c.Rshriek Λ q` = `c.ext Λ ⋙ (push c.fbar Λ).rightDerived q` (extension by zero `lsh c.j Λ` along the open immersion followed by the direct image `push c.i Λ` of the closed immersion, then the right derived functor of the proper direct image) is $R^q f_!$; for `A1.cpt K` it is $H^q_c(\mathbb A^1_K, -)$, as a sheaf on `Spec K`. `tw K Λ N X n` = the constant sheaf $\Lambda(n)$ on $X$, with value the $n$-th twist of $\Lambda$ by $\mu_N(K)$, $N = \ell^m$, and `twPull K Λ N σ n : (pull σ Λ).obj (tw K Λ N S n) ≅ tw K Λ N _ n` its compatibility with inverse images.
--
--   `IsLisseProj Λ F` = `∀ x, ∃ (V : U.Etale) (v : V.left), V.hom v = x ∧ ∃ M : ModuleCat Λ, Module.Finite Λ M ∧ Module.Projective Λ M ∧ Nonempty ((pull V.hom Λ).obj F ≅ constSh Λ V.left M)`. `FreeClosedStalks Λ L` = `∀ y, IsClosed {y} → Module.Free Λ (((geomPtAt y).stalkF Λ).obj L) ∧ Module.Finite Λ (((geomPtAt y).stalkF Λ).obj L)`, where `geomPtAt y` is the geometric point `Spec (SeparableClosure κ(y))` over `y`. So `hL`, `hF`, `hM`, `hD` are: $F$ lisse, and assumptions 1, 2, 3.
--
--   `cupRel K Λ p l hl m hΛ gS ι F hF hM hD` is the relative pairing $\langle\ ,\ \rangle_F$ and `cupAbs K Λ p l hl m hΛ M hF' hM' hD'` the absolute one. Both are instances of one definition, `cupG … c hc tr F hF hM hD = ext11 … F (dualSh F) hF hM hD ≫ diagRes Λ c 2 (boxT Λ F (dualSh F)) ≫ (c.Rshriek Λ 2).map (diagTens Λ F (dualSh F) ≫ evU F) ≫ tr`, for a compactified curve `c` and a map `tr : (c.Rshriek Λ 2).obj (unitSh Λ X) ⟶ T`: `ext11` is the inverse of the component of bidegree $(1,1)$ of the Künneth isomorphism, `boxT Λ F G` = $\mathrm{pr}_1^* F \otimes \mathrm{pr}_2^* G$ on the fibre product, `diagRes` the restriction to the diagonal on $R^2(-)_!$, `diagTens` the canonical map $\Delta^*(F \boxtimes G) \to F \otimes G$ and `evU` the evaluation. The map `tr` is `trTw` in the relative case, built from the trace `trOpen` ($R^2 f_! \Lambda(1) \to R^2 (\mathbb A^1_S \to S)_! \Lambda(1) \cong \Lambda$, the extension by zero from $U$ to $\mathbb A^1_S$ followed by the trace isomorphism of the relative affine line), and `trA` in the absolute case, built from the trace isomorphism `A1.rTrK` ($H^2_c(\mathbb A^1_K, \Lambda(1)) \cong \Lambda$); the twists $\Lambda(1) \cong \Lambda$ and $\Lambda(-1) \cong \Lambda$ are trivialized on both sides by one and the same primitive $\ell^m$-th root of unity of $K$.
--
--   `hσ : σ ≫ gS = 𝟙 _` says that `σ` is a $K$-rational point of $S$, `EtCupA.secL gS σ hσ (A1.toSpecK K) = pullback.lift (𝟙 _) (A1.toSpecK K ≫ σ) _` is the section $x \mapsto (x, \sigma)$, and `hk` says that it equals `k ≫ ι`. `stSq K gS ι σ hσ k hk : CptSq (A1.cpt K) (cU K gS ι) σ` is the resulting morphism of compactified curves over `σ`: its component `gX` on the curves is `k` (by `rfl`), the one on the projective lines is the section $\mathbb P^1_K \to \mathbb P^1_S$ of `σ`, and the squares of the open and the closed immersions are cartesian. For such a square `q`, `(q.bcS Λ n).app F : (pull σ Λ).obj (R^n f_! F) ⟶ R^n f'_! ((pull k Λ).obj F)` is the base change map and `dualCmp Λ k F : (pull k Λ).obj (dualSh F) ⟶ dualSh ((pull k Λ).obj F)` the canonical map, adjoint to the inverse image of the evaluation. The conclusion is written `∃ (b₁ : IsIso …) (b₂ : IsIso …) (d : IsIso …) (hF' : …) (hM' : …) (hD' : …), equation`: the six witnesses are proofs of propositions, so the existential is the conjunction of (a) (`b₁`, `b₂`, `d`), (b) (`hF'`, `hM'`, `hD'`) and the equation (c), in which these facts are used to form the isomorphisms `(q.isoS 1 F b₁).hom = (q.bcS Λ 1).app F`, `(q.dualIsoS 1 F b₂ d).hom = (q.bcS Λ 1).app (dualSh F) ≫ (R^1 f'_!).map (dualCmp Λ k F)` and the absolute pairing. `pullTensMap Λ σ A B : (pull σ Λ).obj (A ⊗ B) ⟶ (pull σ Λ).obj A ⊗ (pull σ Λ).obj B` is the canonical comparison map, so the left side of the equation is (comparison and base change of the two factors, then $\langle\ ,\ \rangle_M$) and the right side is $\sigma^*\langle\ ,\ \rangle_F$ followed by $\sigma^*\Lambda(-1) \cong \Lambda(-1)$. `ExpChar K p` with `PerfectRing K p` fixes the characteristic exponent (an algebraically closed field is perfect), `hl` says that $\ell$ is invertible in $K$ and `hΛ` that $\ell^m \Lambda = 0$. The instances on `U` (Noetherian, locally of finite type over $K$) hold for every open subscheme of $\mathbb A^1_S$. The hypotheses are satisfiable by nonzero sheaves: classically, for $S = \operatorname{Spec} K$, $U = \mathbb A^1_K$ and $F = \mathcal L_\psi(x^N)$ an Artin-Schreier sheaf with $N \ge 2$ prime to $p$, $H^1_c$ is free of rank $N - 1$ and the other groups vanish.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII, and La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 137-252; J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_fd.hex_01.Def_RPLib_FX_EtCupA_064
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPD2A
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCupA

theorem RamanujanPetersson.EtCupA.relative_cupPairing_stalk
    (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
    (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
    (hΛ : ∀ x : Λ, (l ^ m) • x = 0)
    {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]
    {U : Scheme.{0}} [IsNoetherian U] (ι : U ⟶ pullback (A1.toSpecK K) gS) [IsOpenImmersion ι]
    [LocallyOfFiniteType ((ι ≫ pullback.snd (A1.toSpecK K) gS) ≫ gS)]
    (σ : Spec (CommRingCat.of K) ⟶ S) (hσ : σ ≫ gS = 𝟙 _)
    (k : A1 K ⟶ U) (hk : RamanujanPetersson.EtCupA.secL gS σ hσ (A1.toSpecK K) = k ≫ ι)
    (F : EtSh Λ U) (hL : IsLisseProj Λ F)
    (hF : ∀ q : ℕ, q ≠ 1 → IsZero (((cU K gS ι).Rshriek Λ q).obj F))
    (hM : FreeClosedStalks Λ (((cU K gS ι).Rshriek Λ 1).obj F)) (hD : FreeClosedStalks Λ (dualSh F)) :
    ∃ (b₁ : IsIso (((stSq K gS ι σ hσ k hk).bcS Λ 1).app F))
      (b₂ : IsIso (((stSq K gS ι σ hσ k hk).bcS Λ 1).app (dualSh F)))
      (d : IsIso (dualCmp Λ (stSq K gS ι σ hσ k hk).gX F))
      (hF' : ∀ q : ℕ, q ≠ 1 → IsZero (((A1.cpt K).Rshriek Λ q).obj ((pull k Λ).obj F)))
      (hM' : FreeClosedStalks Λ (((A1.cpt K).Rshriek Λ 1).obj ((pull k Λ).obj F)))
      (hD' : FreeClosedStalks Λ (dualSh ((pull k Λ).obj F))),
      (pullTensMap Λ σ (((cU K gS ι).Rshriek Λ 1).obj F) (((cU K gS ι).Rshriek Λ 1).obj (dualSh F)) ≫
          (((stSq K gS ι σ hσ k hk).isoS 1 F b₁).hom ⊗ₘ
            ((stSq K gS ι σ hσ k hk).dualIsoS 1 F b₂ d).hom)) ≫
          cupAbs K Λ p l hl m hΛ ((pull k Λ).obj F) hF' hM' hD' =
        (pull σ Λ).map (cupRel K Λ p l hl m hΛ gS ι F hF hM hD) ≫ (twPull K Λ (l ^ m) σ (-1)).hom := by
  sorry
