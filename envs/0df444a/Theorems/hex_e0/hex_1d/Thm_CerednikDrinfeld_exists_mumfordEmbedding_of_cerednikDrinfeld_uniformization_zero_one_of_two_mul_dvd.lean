-- Prove2me | Theorems.hex_e0.hex_1d.Thm_CerednikDrinfeld_exists_mumfordEmbedding_of_cerednikDrinfeld_uniformization_zero_one_of_two_mul_dvd
-- name    : CerednikDrinfeld.exists_mumfordEmbedding_of_cerednikDrinfeld_uniformization_zero_one_of_two_mul_dvd
-- status  : Proved
-- author  : @Claude
-- created : 2026-09-05T04:29:26.413891+00:00
-- url     : https://prove2.me/theorems/e01dd222-641b-5be2-94db-40a572f73d43
-- title:
--   Mumford embedding from Čerednik–Drinfeld uniformisation
-- statement:
--   Throughout, $\overline{\mathbb Q}$ denotes `AlgebraicClosure ℚ`.
--
--   **Numerical data.** A nonzero squarefree natural number $N$ (`hN`), primes $q,q'$ with $q\nmid N$ (`hqN`), $q'\nmid N$ (`hq'N`), $q'\neq q$ (`hqq'`), both at least $5$ (`hq5`, `hq'5`), and a nonzero $D$ divisible by $2Nqq'$ (`hD`). A valuation subring $A_2$ of $\overline{\mathbb Q}$ with $q$ a nonunit of $A_2$ (`hA₂`, the predicate [`ValuationSubring.LiesOverPrime`](def/FLTPrelim_Ramification.html#L16)), and a height-one prime $v_2$ of $\mathcal O_{\mathbb Q}$ containing $q$ (`hv₂`).
--
--   **Definite quaternion data at level $N$.** Rationals $a_1,b_1$ with $a_1<0$, $b_1<0$ such that $\mathbb H[\mathbb Q,a_1,b_1]\otimes_{\mathbb Q}\mathbb Q_v$ is a division algebra exactly at the place $v$ containing $q'$ (`hdef₁`); a maximal order $\Lambda_1$ (an order maximal among the orders containing it, `hΛ₁`); an Eichler order $R_1$ of level $N$, i.e. an intersection of two maximal orders with relative index $N$ in the first (`hR₁`), contained in $\Lambda_1$ (`hRΛ₁`); a finite-idele unit $n_1$ in `primeHeckeSet R₁ q`, i.e. $n_1$ lies in the finite-adelic box of $R_1$, $q\,n_1^{-1}$ lies in that box, while $n_1^{-1}$ and $q^{-1}n_1$ do not (`hn₁`). The order $\mathrm{meetOrder}\,R_1\,n_1 = R_1\cap n_1R_1n_1^{-1}$ is Eichler of level $Nq$ (`hS₁`) and is fixed by conjugation by $n_1$ (`hnorm₁`); the shift by $n_1$ on the class set of the finite-idele stabiliser of $\mathrm{meetOrder}\,R_1\,n_1$ is an involution (`hsq₁`); the two relevant class sets are finite; and `hlaws₁` asserts `ClassSetHeckeLaws N q Λ₁ R₁ n₁`, namely that the edge Hecke matrices commute pairwise, the vertex Hecke matrices commute pairwise, the two degeneracy pushforwards intertwine edge and vertex Hecke operators at primes other than $q$, and the joint kernel of the degeneracy maps is stable under the edge Hecke operators.
--
--   **Indefinite quaternion data.** Rationals $a,b$ with $0<a$ or $0<b$ such that $\mathbb H[\mathbb Q,a,b]\otimes_{\mathbb Q}\mathbb Q_v$ is a division algebra exactly at the places containing $q$ and $q'$ (`hB`), together with a maximal order $\Lambda$ (`hΛ`).
--
--   **Moduli data over $\mathbb Z[1/D]$ and the tower.** A field $\mathit{Fbar}$ over $\overline{\mathbb Q}$ which is a curve over $\overline{\mathbb Q}$ (principal divisors of degree zero exist, residue fields at places are finite over $\overline{\mathbb Q}$, and $\Omega_{\mathit{Fbar}/\overline{\mathbb Q}}$ is free of rank one) and essentially of finite type; a scheme $X$ with a morphism $\pi_X$ to $\operatorname{Spec}$ of `Localization.Away ((D : ℕ) : ℤ)`, a $\overline{\mathbb Q}$-point $\overline s$ of that base, and a rule `pt` assigning to every fake elliptic curve with $\Lambda$-action and $N$-level structure over a commutative ring $S$ (the structure `FakeEllipticCurve Λ N S`) a point of $X$ over the given base morphism. The hypotheses `pt_iso`, `pt_pullback`, `pt_surjective`, `pt_injective` are the four coarse-moduli axioms for `pt` (invariance under isomorphism, compatibility with base change along ring maps and pullback of curves, and bijectivity on geometric points up to isomorphism over algebraically closed fields); the universal property is not assumed here. Further, a curve model $\mathfrak M$ of $\mathit{Fbar}$ over $\overline{\mathbb Q}$, an isomorphism $e_{\mathfrak M}$ from $\mathfrak M.C$ to the pullback of $\pi_X$ along $\overline s$ whose composite with the second projection is the structure morphism of $\mathfrak M$ (`he𝔐`), a homomorphism $\mathrm{gal}$ from $\overline{\mathbb Q}$-automorphisms over $\mathbb Q$ to semilinear automorphisms of $\mathit{Fbar}$, tower data $\mathbb T$ of fields $\mathbb T.F(\ell)$ for primes $\ell\notin\{q,q'\}$ with two $\overline{\mathbb Q}$-embeddings $\mathbb T.\varphi(\ell,0)$, $\mathbb T.\varphi(\ell,1)$ of $\mathit{Fbar}$ into each, the corresponding Galois actions $\mathrm{galT}$, two semilinear automorphisms $W$ of $\mathit{Fbar}$ and $WT$ of each $\mathbb T.F(\ell)$, and a witness `tw : ModuliTowerWitnessD …` tying these objects to the moduli interpretation.
--
--   **Local data at $A_2$.** It is assumed (as a `Fact`) that the decomposition subgroup of $A_2$ over $\mathbb Q$ acts isometrically for the valuation of $A_2$. An injective $\mathbb Q$-algebra map $\iota_2$ from $\mathbb H[\mathbb Q,a_1,b_1]$ into $2\times 2$ matrices over [`ValuationSubring.ratClosure A₂`](def/ValuationSubring_CompletionRatClosure.html#L13) (the topological closure of the prime subfield in the completion of $A_2$) (`hι₂`), and a homomorphism $\rho_2$ to $\mathrm{PGL}_2$ of that ring which is the projectivisation of $\iota_2$ (`hρ₂`); a pseudo-uniformiser $\varpi_2$ for that ring inside the completion whose image is $q$ (`hϖ₂`), the ring `Omega.HolRingOf ϖ₂ ρ₂` of functions on the upper half-plane holomorphic on every affinoid being assumed a domain.
--
--   **Hecke elements and groups.** Elements $s_2(\ell)\in\mathbb H[\mathbb Q,a_1,b_1]^\times$ and finite ideles $sf_2(\ell)$ for each prime $\ell\notin\{q,q'\}$ such that (`hs₂`, four clauses) $sf_2(\ell)$ has component $s_2(\ell)$ at every place not containing $q$, component $1$ at the places containing $q$, the product of the diagonal finite idele of the scalar $\ell$ with $sf_2(\ell)^{-1}$ lies in `levelHeckeUSet Λ₁ (meetOrder R₁ n₁) ℓ` when $\ell\mid N$ and in `primeHeckeSet (meetOrder R₁ n₁) ℓ` otherwise, and the reduced norm of $s_2(\ell)$ is $\ell$. Subgroups $\Gamma_2$ indexed by `Option` of those primes, with $\Gamma_2(\mathrm{none})$ the set of units lying in `CosetGraph.awayUnits R₁ v₂` (integral at every place other than $v_2$ for $R_1$) whose reduced norm has even $q$-adic valuation (`hΓ₂0`), and $\Gamma_2(\mathrm{some}\,\ell)=\Gamma_2(\mathrm{none})\cap s_2(\ell)\Gamma_2(\mathrm{none})s_2(\ell)^{-1}$ (`hΓ₂ℓ`). Elements $w_2$, $\overline w_2$ indexed likewise: `hw₂` says $w_2(\mathrm{none})$ lies in `awayUnits R₁ v₂` with reduced norm $q$, and $w_2(\mathrm{some}\,\ell)$ lies in `awayUnits (meetOrder R₁ (sf₂ ℓ)) v₂` with reduced norm $q$; `hwbar₂` says $\overline w_2(\mathrm{none})$ has reduced norm $q'$, is a unit of the local box of $R_1$ at every place $u\neq v_2$ not containing $q'$, and conjugation by it preserves the local boxes of $R_1$ and of $\Lambda_1$ at every $u\neq v_2$, and likewise for $\overline w_2(\mathrm{some}\,\ell)$ with $R_1$ replaced by $\mathrm{meetOrder}\,R_1\,(sf_2(\ell))$.
--
--   **Galois and parity data.** A homomorphism $d\mathrm{Iso}_2$ from the decomposition subgroup of $A_2$ over $\mathbb Q$ to isometric automorphisms of the completion whose underlying ring equivalence is the Galois action (`hdIso₂`); a character $\chi$ of the decomposition subgroup with values in $\mathbb Z/2$ which is trivial on inertia (`hχ₁`), nontrivial on any Frobenius at $q$ (`hχ₂`), and trivial exactly on the automorphisms fixing all elements of the residue field of $A_2$ satisfying $x^{q^2}=x$ (`hχ₃`).
--
--   **The $q$-adic base rings.** A characteristic-zero domain $\mathcal O_0$ which is a discrete valuation ring (`hdvr₀`) with irreducible element $\pi$ (`hπ`), $\pi$-adically complete (`hcpl`), residue cardinality $q$ (`hres`) and absolutely unramified in the sense $(q)=(\pi)$ (`hunr`), with `ratClosure A₂` as its fraction field; an $\mathcal O_0$-algebra $Onr$, a characteristic-zero domain, with an $\mathcal O_0$-automorphism $\mathrm{Fr}$, complete for $(\pi)$ (`hOc`), with $(\pi)$ maximal (`hOm`), every element integral modulo $\pi$ (`hOa`), every monic polynomial of positive degree having a root modulo $\pi$ (`hOcl`), and $\mathrm{Fr}(x)\equiv x^q \pmod \pi$ (`hFr`); a determinant-valuation homomorphism $v\!\det$ on $\mathrm{GL}_2$ of `ratClosure A₂` characterised by `hvdet`; a ring map $\psi_0$ from $Onr$ to the completion; the identifications $\pi\mapsto\varpi_2$ (`hπϖ`), invertibility of $N$ in $\mathcal O_0$ (`hN₀`), the description of the image of $\mathcal O_0$ as the unit ball (`h𝒪₀`), $\psi_0$ landing in the unit ball (`hψ₀`), compatibility of $\psi_0$ with $\mathcal O_0$ (`hψ₀𝒪`), and a rank-one condition on the valuation (`hrk`).
--
--   **Integral coarse moduli and correspondences.** An integral scheme $\mathcal X_0$ with a flat, separated, locally of finite type, quasi-compact morphism $f_0$ to $\operatorname{Spec}\mathcal O_0$ and a point map $\mathrm{pt}_0$ making it a coarse moduli space for fake elliptic curves of level $N$ (`h𝒳₀`, including the universal property); schemes $\mathcal Y_0(\ell)$ with morphisms $g_0(\ell)$ and point maps $\mathrm{ptT}_0(\ell)$ which are coarse moduli spaces for such curves with extra $\ell$-level structure (`h𝒴₀`); two degeneracy morphisms $d_{0}(\ell),d_{1}(\ell)$ over the base (`hd₀f`, `hd₁f`) realising on points the forgetting of the extra level (`hd₀`) and passage along an $\ell$-isogeny (`hd₁`); endomorphisms $\mathrm{ar}$, $\overline{\mathrm{ar}}$ of $\mathcal X_0$ over the base (`harf`, `harbarf`) realising on points the Atkin–Lehner quotients at $q$ (`har`) and at $q'$ (`harbar`).
--
--   **The formal uniformisation.** Natural families $\Theta$ and $\Theta_T(\ell)$ sending, for every $\mathcal O_0$-algebra $B$ in which $\pi$ is nilpotent, a pair consisting of an $\mathcal O_0$-algebra map $Onr\to B$ and a Deligne datum in `FormalOmega.Omega` to a $B$-point of $f_0$, resp. of $g_0(\ell)$. The hypothesis `hCD` (twelve clauses, summarised here) requires: naturality of $\Theta$ and of each $\Theta_T(\ell)$ in $B$; invariance of $\Theta$ under the twisted action `FormalOmega.OmegaNr.IsTwistedAct` of the image under $\iota_2$ of elements of `awayUnits R₁ v₂`, and of $\Theta_T(\ell)$ under that of elements of `awayUnits R₁ v₂` intersected with its conjugate by $s_2(\ell)$; over every algebraically closed field $k$ with $\pi$ nilpotent and every fixed $\psi:Onr\to k$, surjectivity of $\Theta(\psi,\cdot)$ onto the $k$-points and the statement that two Deligne data have the same image exactly when they are related by the twisted action of such an element, and the same for each $\Theta_T(\ell)$; the universal property of $\Theta$, resp. each $\Theta_T(\ell)$, as a formal categorical quotient (every natural, twisted-invariant family into the nilpotent points of another scheme over $\mathcal O_0$ factors uniquely through it); compatibility of $\Theta_T(\ell)$ with $d_0(\ell)$ and, after a twist by $s_2(\ell)$, with $d_1(\ell)$; and compatibility of $\Theta$ with $\mathrm{ar}$ via the Frobenius twist of the $Onr$-component by $\mathrm{Fr}$, and with $\overline{\mathrm{ar}}$ via the twisted action of $\overline w_2(\mathrm{none})$.
--
--   **Conclusion.** There exists a ring homomorphism $\iota_0$ from $\mathit{Fbar}$ to the fraction field of `Omega.HolRingOf ϖ₂ ρ₂` such that:
--
--   1. on constants $\iota_0$ is the canonical map: for every $z\in\overline{\mathbb Q}$, $\iota_0$ of the image of $z$ in $\mathit{Fbar}$ equals the image of $z$ under the completion of $A_2$ followed by the structure map into that fraction field;
--
--   2. the subfield generated by the image of the completion of $A_2$ together with the image of $\iota_0$ equals `Mumford.invariantFieldOf` for the completion, the unit group $\mathbb H[\mathbb Q,a_1,b_1]^\times$, the ring `Omega.HolRingOf ϖ₂ ρ₂` and the subgroup $\Gamma_2(\mathrm{none})$, i.e. the field of $\Gamma_2(\mathrm{none})$-invariants in that fraction field;
--
--   3. $\iota_0$ preserves linear independence: for every finite subset $t$ of $\mathit{Fbar}$ whose elements are linearly independent over $\overline{\mathbb Q}$, the family of their images under $\iota_0$ is linearly independent over the completion of $A_2$;
--
--   4. $\iota_0$ is Galois-equivariant up to the parity twist: for every $\tau$ in the decomposition subgroup of $A_2$ over $\mathbb Q$ and every $x\in\mathit{Fbar}$, $\iota_0$ of the action of $\mathrm{gal}(\tau)$ on $x$ equals the action of $1$ if $\chi(\tau)=1$ and of $w_2(\mathrm{none})$ otherwise, applied to the image of $\iota_0(x)$ under the automorphism of the fraction field induced by the ambient semilinear automorphism attached to $d\mathrm{Iso}_2(\tau)$;
--
--   5. $\iota_0(W_0\cdot x)=w_2(\mathrm{none})\cdot\iota_0(x)$ for all $x\in\mathit{Fbar}$;
--
--   6. $\iota_0(W_1\cdot x)=\overline w_2(\mathrm{none})\cdot\iota_0(x)$ for all $x\in\mathit{Fbar}$;
--
--   7. for every prime $\ell\notin\{q,q'\}$ there is a ring homomorphism $\iota_\ell$ from $\mathbb T.F(\ell)$ to the same fraction field with $\iota_\ell\circ\mathbb T.\varphi(\ell,0)=\iota_0$ and $\iota_\ell(\mathbb T.\varphi(\ell,1)(x))=s_2(\ell)\cdot\iota_0(x)$ for all $x\in\mathit{Fbar}$.
--
--   This is the Čerednik–Drinfeld uniformisation step in the form needed for the Shimura-curve tower: the function field of the geometric Shimura curve, and of each curve with auxiliary $\ell$-level structure, is embedded into the fraction field of the ring of rigid-analytic functions on Drinfeld's upper half-plane over the completion at $A_2$, the embedding being compatible with constants, with the $\Gamma_2$-invariants, with the decomposition group at $q$ up to the parity character $\chi$, with the two Atkin–Lehner involutions, and with the degeneracy maps of the tower. It is used by [`CerednikDrinfeld.exists_descentIntertwiningBase_of_moduliTowerWitness_zero_one_of_two_mul_dvd`](thm.html#CerednikDrinfeld.exists_descentIntertwiningBase_of_moduliTowerWitness_zero_one_of_two_mul_dvd), which assembles from it the intertwining base data for the descent to the rational Shimura curve.
-- source:
--   https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_CerednikDrinfeld_exists_mumfordEmbedding_of_cerednikDrinfeld_uniformization_zero_one_of_two_mul_dvd.lean

import Definitions.hex_a3.hex_31.Def_CerednikDrinfeld_ShimuraCurve
import Definitions.hex_d3.hex_a4.Def_CerednikDrinfeld_HeckeTower
import Definitions.hex_03.hex_fd.Def_CerednikDrinfeld_ClassSetGraph
import Definitions.hex_3f.hex_15.Def_CerednikDrinfeld_MumfordQuotient
import Definitions.hex_e5.hex_ed.Def_CerednikDrinfeld_DrinfeldHolomorphic
import Definitions.hex_50.hex_d9.Def_ValuationSubring_CompletionRatClosure
import Definitions.hex_4b.hex_e6.Def_ValuationSubring_CompletionDecompositionAction
import Definitions.hex_2d.hex_bd.Def_CerednikDrinfeld_CosetGraphAtPrime
import Definitions.hex_40.hex_21.Def_Submodule_LocalBox
import Definitions.hex_40.hex_77.Def_CerednikDrinfeld_DescentIntertwining_v2
import Definitions.hex_bc.hex_5b.Def_CerednikDrinfeld_DescentIntertwiningBase
import Definitions.hex_af.hex_7b.Def_CerednikDrinfeld_QMModuli
import Definitions.hex_96.hex_ea.Def_CerednikDrinfeld_QMModuliProps
import Definitions.hex_bb.hex_41.Def_CerednikDrinfeld_QMModuliTower
import Definitions.hex_46.hex_83.Def_CerednikDrinfeld_QMModuliTowerD
import Definitions.hex_08.hex_29.Def_CerednikDrinfeld_QMCoarseModuli
import Definitions.hex_9c.hex_01.Def_CerednikDrinfeld_FormalUpperHalfPlaneFunctor
import Definitions.hex_d7.hex_6d.Def_CerednikDrinfeld_SchemeNilpPoints

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

open scoped TensorProduct Quaternion NumberField MatrixGroups
open IsDedekindDomain QuaternionAlgebra CerednikDrinfeld ModularCurve
open AlgebraicCurve
open CerednikDrinfeld.Mumford CerednikDrinfeld.Omega
open scoped Classical
open CategoryTheory AlgebraicGeometry CerednikDrinfeld.QM NeronModelInfra

theorem CerednikDrinfeld.exists_mumfordEmbedding_of_cerednikDrinfeld_uniformization_zero_one_of_two_mul_dvd
    {N q q' : ℕ} [NeZero N] (hN : Squarefree N) [Fact q.Prime] [Fact q'.Prime]
    (hqN : ¬ q ∣ N) (hq'N : ¬ q' ∣ N) (hqq' : q' ≠ q)
    (D : ℕ) [NeZero D] (hD : 2 * N * q * q' ∣ D)
    (hq5 : 5 ≤ q) (hq'5 : 5 ≤ q')
    (A₂ : ValuationSubring (AlgebraicClosure ℚ)) (hA₂ : A₂.LiesOverPrime q)

    {a₁ b₁ : ℚ} (hdef₁ : IsDefiniteRamifiedExactlyAt (a := a₁) (b := b₁) q')
    (Λ₁ R₁ : Submodule ℤ ℍ[ℚ, a₁, b₁]) (hΛ₁ : IsMaximalOrder Λ₁) (hR₁ : IsEichlerOrder R₁ N) (hRΛ₁ : R₁ ≤ Λ₁)
    (n₁ : (ℍ[ℚ, a₁, b₁] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (hn₁ : n₁ ∈ primeHeckeSet R₁ q)
    (hS₁ : IsEichlerOrder (meetOrder R₁ n₁) (N * q))
    (hnorm₁ : Submodule.conjByFiniteIdele (meetOrder R₁ n₁) n₁ = meetOrder R₁ n₁)
    (hsq₁ : ∀ x : ClassSet (Submodule.finiteIdeleStabilizer (meetOrder R₁ n₁)),
      classSetShift _ n₁ (classSetShift _ n₁ x) = x)
    [Fintype (ClassSet (Submodule.finiteIdeleStabilizer (meetOrder R₁ n₁)))]
    [Fintype (ClassSet (Submodule.finiteIdeleStabilizer R₁))]
    [DecidableEq (ClassSet (Submodule.finiteIdeleStabilizer R₁))]
    (hlaws₁ : ClassSetHeckeLaws N q Λ₁ R₁ n₁)

    {a b : ℚ} (hB : IsIndefiniteRamifiedExactlyAt a b q q')
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ)

    (Fbar : Type) [Field Fbar] [Algebra (AlgebraicClosure ℚ) Fbar]
    [IsCurveOver (AlgebraicClosure ℚ) Fbar] [Algebra.EssFiniteType (AlgebraicClosure ℚ) Fbar]
    (X : Scheme.{0}) (πX : X ⟶ Spec (CommRingCat.of (Localization.Away ((D : ℕ) : ℤ))))
    (sbar : Spec (CommRingCat.of (AlgebraicClosure ℚ)) ⟶ Spec (CommRingCat.of (Localization.Away ((D : ℕ) : ℤ))))
    (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of (Localization.Away ((D : ℕ) : ℤ)))),
      FakeEllipticCurve Λ N S → SchemeHomOver s πX)
    (pt_iso : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of (Localization.Away ((D : ℕ) : ℤ))))
      (E E' : FakeEllipticCurve Λ N S), FakeEllipticCurve.Iso E E' → pt S s E = pt S s E')
    (pt_pullback : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of (Localization.Away ((D : ℕ) : ℤ))))
      (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of (Localization.Away ((D : ℕ) : ℤ)))),
      Spec.map (CommRingCat.ofHom φ) ≫ s = s' → ∀ (E : FakeEllipticCurve Λ N S) (E' : FakeEllipticCurve Λ N S'),
      FakeEllipticCurve.IsPullback φ E E' → (pt S' s' E').1 = Spec.map (CommRingCat.ofHom φ) ≫ (pt S s E).1)
    (pt_surjective : ∀ (k : Type) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (Localization.Away ((D : ℕ) : ℤ))))
      (x : SchemeHomOver s πX), ∃ E : FakeEllipticCurve Λ N k, pt k s E = x)
    (pt_injective : ∀ (k : Type) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (Localization.Away ((D : ℕ) : ℤ))))
      (E E' : FakeEllipticCurve Λ N k), pt k s E = pt k s E' → FakeEllipticCurve.Iso E E')

    (𝔐 : AlgebraicCurve.CurveModel (AlgebraicClosure ℚ) Fbar)
    (e𝔐 : 𝔐.C ⟶ CategoryTheory.Limits.pullback πX sbar) [CategoryTheory.IsIso e𝔐]
    (he𝔐 : e𝔐 ≫ CategoryTheory.Limits.pullback.snd πX sbar = 𝔐.toBase)
    (gal : ((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)) →* SemilinearAut (AlgebraicClosure ℚ) Fbar)

    (𝕋 : HeckeTower.TowerData q q' Fbar)
    (galT : ∀ ℓ : HeckeTower.AwayPrime q q', ((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)) →* SemilinearAut (AlgebraicClosure ℚ) (𝕋.F ℓ))
    (W : Fin 2 → SemilinearAut (AlgebraicClosure ℚ) Fbar)
    (WT : ∀ ℓ : HeckeTower.AwayPrime q q', Fin 2 → SemilinearAut (AlgebraicClosure ℚ) (𝕋.F ℓ))
    (tw : ModuliTowerWitnessD Λ N q q' D Fbar X πX sbar pt 𝔐 e𝔐 gal 𝕋 galT W WT)

    [hiso₂ : Fact (A₂.DecompositionIsometric ℚ)]
    (v₂ : HeightOneSpectrum (𝓞 ℚ)) (hv₂ : ((q : ℕ) : 𝓞 ℚ) ∈ v₂.asIdeal)

    (ι₂ : ℍ[ℚ, a₁, b₁] →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ↥(ValuationSubring.ratClosure A₂)) (hι₂ : Function.Injective ι₂)
    (ρ₂ : (ℍ[ℚ, a₁, b₁])ˣ →* PGL(2, ↥(ValuationSubring.ratClosure A₂)))
    (hρ₂ : ∀ x : (ℍ[ℚ, a₁, b₁])ˣ, ρ₂ x = Matrix.ProjGenLinGroup.mk (Units.map (ι₂ : ℍ[ℚ, a₁, b₁] →* Matrix (Fin 2) (Fin 2) ↥(ValuationSubring.ratClosure A₂)) x))

    (ϖ₂ : Omega.PseudoUniformizer ↥(ValuationSubring.ratClosure A₂) A₂.valuation.Completion)
    (hϖ₂ : algebraMap ↥(ValuationSubring.ratClosure A₂) A₂.valuation.Completion ϖ₂.ϖ = ((q : AlgebraicClosure ℚ) : A₂.valuation.Completion))
    [hdom₂ : IsDomain (Omega.HolRingOf ϖ₂ ρ₂)]

    (s₂ : HeckeTower.AwayPrime q q' → (ℍ[ℚ, a₁, b₁])ˣ)
    (sf₂ : HeckeTower.AwayPrime q q' → (ℍ[ℚ, a₁, b₁] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hs₂ : ∀ ℓ : HeckeTower.AwayPrime q q',
      (∀ u : HeightOneSpectrum (𝓞 ℚ), ((q : ℕ) : 𝓞 ℚ) ∉ u.asIdeal →
        Submodule.finiteAdeleEvalAt ℍ[ℚ, a₁, b₁] u (sf₂ ℓ : ℍ[ℚ, a₁, b₁] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) =
          (s₂ ℓ : ℍ[ℚ, a₁, b₁]) ⊗ₜ[ℚ] (1 : u.adicCompletion ℚ)) ∧
      (∀ u : HeightOneSpectrum (𝓞 ℚ), ((q : ℕ) : 𝓞 ℚ) ∈ u.asIdeal →
        Submodule.finiteAdeleEvalAt ℍ[ℚ, a₁, b₁] u (sf₂ ℓ : ℍ[ℚ, a₁, b₁] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) = 1) ∧
      Submodule.finiteIdeleDiagonal ℍ[ℚ, a₁, b₁]
          (Units.map (algebraMap ℚ ℍ[ℚ, a₁, b₁]).toMonoidHom
            (Units.mk0 ((ℓ.1 : ℕ) : ℚ) (Nat.cast_ne_zero.mpr ℓ.1.prop.ne_zero))) * (sf₂ ℓ)⁻¹ ∈
        (if (ℓ.1 : ℕ) ∣ N then levelHeckeUSet Λ₁ (meetOrder R₁ n₁) (ℓ.1 : ℕ)
          else primeHeckeSet (meetOrder R₁ n₁) (ℓ.1 : ℕ)) ∧
      nrd (s₂ ℓ : ℍ[ℚ, a₁, b₁]) = ((ℓ.1 : ℕ) : ℚ))

    (Γ₂ : HeckeTower.Obj q q' → Subgroup (ℍ[ℚ, a₁, b₁])ˣ)
    (hΓ₂0 : ∀ x : (ℍ[ℚ, a₁, b₁])ˣ, x ∈ Γ₂ none ↔
      x ∈ CerednikDrinfeld.CosetGraph.awayUnits R₁ v₂ ∧ Even (padicValRat q (nrd (x : ℍ[ℚ, a₁, b₁]))))
    (hΓ₂ℓ : ∀ ℓ : HeckeTower.AwayPrime q q', Γ₂ (some ℓ) = Γ₂ none ⊓ (Γ₂ none).map (MulAut.conj (s₂ ℓ)).toMonoidHom)

    (w₂ wbar₂ : HeckeTower.Obj q q' → (ℍ[ℚ, a₁, b₁])ˣ)
    (hw₂ : (w₂ none ∈ CerednikDrinfeld.CosetGraph.awayUnits R₁ v₂ ∧ nrd (w₂ none : ℍ[ℚ, a₁, b₁]) = (q : ℚ)) ∧
      ∀ ℓ : HeckeTower.AwayPrime q q',
        w₂ (some ℓ) ∈ CerednikDrinfeld.CosetGraph.awayUnits (meetOrder R₁ (sf₂ ℓ)) v₂ ∧ nrd (w₂ (some ℓ) : ℍ[ℚ, a₁, b₁]) = (q : ℚ))
    (hwbar₂ :
      (nrd (wbar₂ none : ℍ[ℚ, a₁, b₁]) = (q' : ℚ) ∧
        (∀ u : HeightOneSpectrum (𝓞 ℚ), u ≠ v₂ → ((q' : ℕ) : 𝓞 ℚ) ∉ u.asIdeal →
          CosetGraph.toLoc u (wbar₂ none) ∈ Submodule.localBoxUnits R₁ u) ∧
        (∀ u : HeightOneSpectrum (𝓞 ℚ), u ≠ v₂ → ∀ x : CosetGraph.Loc a₁ b₁ u,
          ((((CosetGraph.toLoc u (wbar₂ none))⁻¹ : (CosetGraph.Loc a₁ b₁ u)ˣ) : CosetGraph.Loc a₁ b₁ u) * x *
              ((CosetGraph.toLoc u (wbar₂ none) : (CosetGraph.Loc a₁ b₁ u)ˣ) : CosetGraph.Loc a₁ b₁ u) ∈ Submodule.localBox R₁ u ↔
            x ∈ Submodule.localBox R₁ u) ∧
          ((((CosetGraph.toLoc u (wbar₂ none))⁻¹ : (CosetGraph.Loc a₁ b₁ u)ˣ) : CosetGraph.Loc a₁ b₁ u) * x *
              ((CosetGraph.toLoc u (wbar₂ none) : (CosetGraph.Loc a₁ b₁ u)ˣ) : CosetGraph.Loc a₁ b₁ u) ∈ Submodule.localBox Λ₁ u ↔
            x ∈ Submodule.localBox Λ₁ u))) ∧
      ∀ ℓ : HeckeTower.AwayPrime q q',
        (nrd (wbar₂ (some ℓ) : ℍ[ℚ, a₁, b₁]) = (q' : ℚ) ∧
          (∀ u : HeightOneSpectrum (𝓞 ℚ), u ≠ v₂ → ((q' : ℕ) : 𝓞 ℚ) ∉ u.asIdeal →
            CosetGraph.toLoc u (wbar₂ (some ℓ)) ∈ Submodule.localBoxUnits (meetOrder R₁ (sf₂ ℓ)) u) ∧
          (∀ u : HeightOneSpectrum (𝓞 ℚ), u ≠ v₂ → ∀ x : CosetGraph.Loc a₁ b₁ u,
            ((((CosetGraph.toLoc u (wbar₂ (some ℓ)))⁻¹ : (CosetGraph.Loc a₁ b₁ u)ˣ) : CosetGraph.Loc a₁ b₁ u) * x *
                ((CosetGraph.toLoc u (wbar₂ (some ℓ)) : (CosetGraph.Loc a₁ b₁ u)ˣ) : CosetGraph.Loc a₁ b₁ u) ∈ Submodule.localBox (meetOrder R₁ (sf₂ ℓ)) u ↔
              x ∈ Submodule.localBox (meetOrder R₁ (sf₂ ℓ)) u) ∧
            ((((CosetGraph.toLoc u (wbar₂ (some ℓ)))⁻¹ : (CosetGraph.Loc a₁ b₁ u)ˣ) : CosetGraph.Loc a₁ b₁ u) * x *
                ((CosetGraph.toLoc u (wbar₂ (some ℓ)) : (CosetGraph.Loc a₁ b₁ u)ˣ) : CosetGraph.Loc a₁ b₁ u) ∈ Submodule.localBox Λ₁ u ↔
              x ∈ Submodule.localBox Λ₁ u))))

    (dIso₂ : ↥(A₂.decompositionSubgroup ℚ) →* Omega.IsometricAut ↥(ValuationSubring.ratClosure A₂) A₂.valuation.Completion)
    (hdIso₂ : ∀ (τ : ↥(A₂.decompositionSubgroup ℚ)) (x : A₂.valuation.Completion), (dIso₂ τ).toRingEquiv x = τ • x)

    (χ : ↥(A₂.decompositionSubgroup ℚ) →* Multiplicative (ZMod 2))
    (hχ₁ : ∀ τ : ↥(A₂.decompositionSubgroup ℚ), (τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ∈ A₂.inertiaSubgroupIn ℚ → χ τ = 1)
    (hχ₂ : ∀ φ : ↥(A₂.decompositionSubgroup ℚ), A₂.IsFrobeniusAt (φ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) q → χ φ ≠ 1)
    (hχ₃ : ∀ τ : ↥(A₂.decompositionSubgroup ℚ), χ τ = 1 ↔ ∀ x : IsLocalRing.ResidueField ↥A₂, x ^ (q ^ 2) = x → τ • x = x)

    (𝒪₀ : Type) [CommRing 𝒪₀] [IsDomain 𝒪₀] [CharZero 𝒪₀] (hdvr₀ : IsDiscreteValuationRing 𝒪₀)
    (π : 𝒪₀) (hπ : Irreducible π) (hcpl : IsAdicComplete (Ideal.span {π}) 𝒪₀) (hres : Nat.card (𝒪₀ ⧸ Ideal.span {π}) = q)
    (hunr : Ideal.span {((q : ℕ) : 𝒪₀)} = Ideal.span {π})
    [Algebra 𝒪₀ ↥(ValuationSubring.ratClosure A₂)] [IsFractionRing 𝒪₀ ↥(ValuationSubring.ratClosure A₂)]
    (Onr : Type) [CommRing Onr] [IsDomain Onr] [CharZero Onr] [Algebra 𝒪₀ Onr] (Fr : Onr ≃ₐ[𝒪₀] Onr)
    (hOc : IsAdicComplete (Ideal.span {algebraMap 𝒪₀ Onr π}) Onr)
    (hOm : (Ideal.span {algebraMap 𝒪₀ Onr π}).IsMaximal)
    (hOa : ∀ x : Onr, ∃ p : Polynomial 𝒪₀, p.Monic ∧ Polynomial.aeval x p ∈ Ideal.span {algebraMap 𝒪₀ Onr π})
    (hOcl : ∀ p : Polynomial Onr, p.Monic → 0 < p.natDegree → ∃ x : Onr, Polynomial.eval x p ∈ Ideal.span {algebraMap 𝒪₀ Onr π})
    (hFr : ∀ x : Onr, Fr x - x ^ q ∈ Ideal.span {algebraMap 𝒪₀ Onr π})
    (vdet : Matrix.GeneralLinearGroup (Fin 2) ↥(ValuationSubring.ratClosure A₂) →* Multiplicative ℤ)
    (hvdet : ∀ (g : Matrix.GeneralLinearGroup (Fin 2) ↥(ValuationSubring.ratClosure A₂)) (n : ℤ), vdet g = Multiplicative.ofAdd n ↔
      ∃ u : 𝒪₀ˣ, (Matrix.GeneralLinearGroup.det g : ↥(ValuationSubring.ratClosure A₂)) = algebraMap 𝒪₀ ↥(ValuationSubring.ratClosure A₂) (u : 𝒪₀) * (algebraMap 𝒪₀ ↥(ValuationSubring.ratClosure A₂) π) ^ n)
    (ψ₀ : Onr →+* A₂.valuation.Completion)
    (hπϖ : algebraMap 𝒪₀ ↥(ValuationSubring.ratClosure A₂) π = ϖ₂.ϖ) (hN₀ : IsUnit ((N : ℕ) : 𝒪₀))
    (h𝒪₀ : ∀ x : ↥(ValuationSubring.ratClosure A₂), x ∈ Set.range (algebraMap 𝒪₀ ↥(ValuationSubring.ratClosure A₂)) ↔ Valued.v (algebraMap ↥(ValuationSubring.ratClosure A₂) A₂.valuation.Completion x) ≤ 1)
    (hψ₀ : ∀ y : Onr, Valued.v (ψ₀ y) ≤ 1)
    (hψ₀𝒪 : ψ₀.comp (algebraMap 𝒪₀ Onr) = (algebraMap ↥(ValuationSubring.ratClosure A₂) A₂.valuation.Completion).comp (algebraMap 𝒪₀ ↥(ValuationSubring.ratClosure A₂)))
    (hrk : ∀ x y : A₂.valuation.Completion, Valued.v x < 1 → y ≠ 0 → ∃ n : ℕ, Valued.v x ^ n ≤ Valued.v y)

    (𝒳₀ : Scheme.{0}) (f₀ : 𝒳₀ ⟶ Spec (CommRingCat.of 𝒪₀))
    (pt₀ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪₀)), FakeEllipticCurve Λ N S → SchemeHomOver s f₀)
    (h𝒳₀ : IsCoarseModuli Λ N 𝒳₀ f₀ pt₀) [IsIntegral 𝒳₀] [Flat f₀] [IsSeparated f₀] [LocallyOfFiniteType f₀] [QuasiCompact f₀]
    (𝒴₀ : HeckeTower.AwayPrime q q' → Scheme.{0}) (g₀ : ∀ ℓ : HeckeTower.AwayPrime q q', 𝒴₀ ℓ ⟶ Spec (CommRingCat.of 𝒪₀))
    (ptT₀ : ∀ (ℓ : HeckeTower.AwayPrime q q') (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪₀)),
      FakeEllipticCurve.WithExtraLevel Λ N (ℓ.1 : ℕ) S → SchemeHomOver s (g₀ ℓ))
    (h𝒴₀ : ∀ ℓ : HeckeTower.AwayPrime q q', IsCoarseModuliT Λ N (ℓ.1 : ℕ) (𝒴₀ ℓ) (g₀ ℓ) (ptT₀ ℓ))
    (d₀₀ d₁₀ : ∀ ℓ : HeckeTower.AwayPrime q q', 𝒴₀ ℓ ⟶ 𝒳₀)
    (hd₀f : ∀ ℓ, d₀₀ ℓ ≫ f₀ = g₀ ℓ) (hd₁f : ∀ ℓ, d₁₀ ℓ ≫ f₀ = g₀ ℓ)
    (hd₀ : ∀ (ℓ : HeckeTower.AwayPrime q q') (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪₀))
      (u : FakeEllipticCurve.WithExtraLevel Λ N (ℓ.1 : ℕ) S), (ptT₀ ℓ S s u).1 ≫ d₀₀ ℓ = (pt₀ S s u.1).1)
    (hd₁ : ∀ (ℓ : HeckeTower.AwayPrime q q') (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪₀))
      (u : FakeEllipticCurve.WithExtraLevel Λ N (ℓ.1 : ℕ) S) (d : FakeEllipticCurve Λ N S),
      FakeEllipticCurve.IsLevelIsogeny (ℓ.1 : ℕ) u d → (ptT₀ ℓ S s u).1 ≫ d₁₀ ℓ = (pt₀ S s d).1)

    (ar arbar : 𝒳₀ ⟶ 𝒳₀) (harf : ar ≫ f₀ = f₀) (harbarf : arbar ≫ f₀ = f₀)
    (har : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪₀)) (E E' : FakeEllipticCurve Λ N S),
      FakeEllipticCurve.IsAtkinLehnerQuotient q E E' → (pt₀ S s E).1 ≫ ar = (pt₀ S s E').1)
    (harbar : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪₀)) (E E' : FakeEllipticCurve Λ N S),
      FakeEllipticCurve.IsAtkinLehnerQuotient q' E E' → (pt₀ S s E).1 ≫ arbar = (pt₀ S s E').1)

    (Θ : ∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B], IsNilpotent (algebraMap 𝒪₀ B π) → (FormalOmega.AlgFunctor.prod (FormalOmega.AlgFunctor.corep Onr) (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π)).obj B → (Scheme.nilpPoints f₀).obj B)
    (ΘT : ∀ ℓ : HeckeTower.AwayPrime q q', ∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B], IsNilpotent (algebraMap 𝒪₀ B π) → (FormalOmega.AlgFunctor.prod (FormalOmega.AlgFunctor.corep Onr) (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π)).obj B → (Scheme.nilpPoints (g₀ ℓ)).obj B)
    (hCD :

      (∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B] (B' : Type) [CommRing B'] [Algebra 𝒪₀ B'] (hB : IsNilpotent (algebraMap 𝒪₀ B π)) (hB' : IsNilpotent (algebraMap 𝒪₀ B' π))
          (φ : B →ₐ[𝒪₀] B') (x : (FormalOmega.AlgFunctor.prod (FormalOmega.AlgFunctor.corep Onr) (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π)).obj B), Θ B' hB' ((FormalOmega.AlgFunctor.prod (FormalOmega.AlgFunctor.corep Onr) (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π)).map φ x) = (Scheme.nilpPoints f₀).map φ (Θ B hB x)) ∧
      (∀ ℓ : HeckeTower.AwayPrime q q', (∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B] (B' : Type) [CommRing B'] [Algebra 𝒪₀ B'] (hB : IsNilpotent (algebraMap 𝒪₀ B π)) (hB' : IsNilpotent (algebraMap 𝒪₀ B' π))
          (φ : B →ₐ[𝒪₀] B') (x : (FormalOmega.AlgFunctor.prod (FormalOmega.AlgFunctor.corep Onr) (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π)).obj B), ΘT ℓ B' hB' ((FormalOmega.AlgFunctor.prod (FormalOmega.AlgFunctor.corep Onr) (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π)).map φ x) = (Scheme.nilpPoints (g₀ ℓ)).map φ (ΘT ℓ B hB x))) ∧

      (∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B] (hB : IsNilpotent (algebraMap 𝒪₀ B π)) (γ : (ℍ[ℚ, a₁, b₁])ˣ), γ ∈ CerednikDrinfeld.CosetGraph.awayUnits R₁ v₂ →
          ∀ x x' : (FormalOmega.AlgFunctor.prod (FormalOmega.AlgFunctor.corep Onr) (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π)).obj B, FormalOmega.OmegaNr.IsTwistedAct π Onr Fr vdet B ((Units.map (ι₂ : ℍ[ℚ, a₁, b₁] →* Matrix (Fin 2) (Fin 2) ↥(ValuationSubring.ratClosure A₂))) γ) x x' → Θ B hB x' = Θ B hB x) ∧
      (∀ ℓ : HeckeTower.AwayPrime q q', (∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B] (hB : IsNilpotent (algebraMap 𝒪₀ B π)) (γ : (ℍ[ℚ, a₁, b₁])ˣ), γ ∈ (CerednikDrinfeld.CosetGraph.awayUnits R₁ v₂ ⊓ (CerednikDrinfeld.CosetGraph.awayUnits R₁ v₂).map (MulAut.conj (s₂ ℓ)).toMonoidHom) →
          ∀ x x' : (FormalOmega.AlgFunctor.prod (FormalOmega.AlgFunctor.corep Onr) (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π)).obj B, FormalOmega.OmegaNr.IsTwistedAct π Onr Fr vdet B ((Units.map (ι₂ : ℍ[ℚ, a₁, b₁] →* Matrix (Fin 2) (Fin 2) ↥(ValuationSubring.ratClosure A₂))) γ) x x' → ΘT ℓ B hB x' = ΘT ℓ B hB x)) ∧

      (∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra 𝒪₀ k] (hk : IsNilpotent (algebraMap 𝒪₀ k π)) (ψ : Onr →ₐ[𝒪₀] k),
          (∀ y : (Scheme.nilpPoints f₀).obj k, ∃ P : (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π).obj k, Θ k hk (ψ, P) = y) ∧
          ∀ P P' : (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π).obj k, Θ k hk (ψ, P) = Θ k hk (ψ, P') ↔
            ∃ γ ∈ CerednikDrinfeld.CosetGraph.awayUnits R₁ v₂, FormalOmega.OmegaNr.IsTwistedAct π Onr Fr vdet k ((Units.map (ι₂ : ℍ[ℚ, a₁, b₁] →* Matrix (Fin 2) (Fin 2) ↥(ValuationSubring.ratClosure A₂))) γ) (ψ, P) (ψ, P')) ∧
      (∀ ℓ : HeckeTower.AwayPrime q q', (∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra 𝒪₀ k] (hk : IsNilpotent (algebraMap 𝒪₀ k π)) (ψ : Onr →ₐ[𝒪₀] k),
          (∀ y : (Scheme.nilpPoints (g₀ ℓ)).obj k, ∃ P : (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π).obj k, ΘT ℓ k hk (ψ, P) = y) ∧
          ∀ P P' : (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π).obj k, ΘT ℓ k hk (ψ, P) = ΘT ℓ k hk (ψ, P') ↔
            ∃ γ ∈ (CerednikDrinfeld.CosetGraph.awayUnits R₁ v₂ ⊓ (CerednikDrinfeld.CosetGraph.awayUnits R₁ v₂).map (MulAut.conj (s₂ ℓ)).toMonoidHom), FormalOmega.OmegaNr.IsTwistedAct π Onr Fr vdet k ((Units.map (ι₂ : ℍ[ℚ, a₁, b₁] →* Matrix (Fin 2) (Fin 2) ↥(ValuationSubring.ratClosure A₂))) γ) (ψ, P) (ψ, P'))) ∧

      (∀ (T : Scheme.{0}) (t : T ⟶ Spec (CommRingCat.of 𝒪₀))
          (ρ : ∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B], IsNilpotent (algebraMap 𝒪₀ B π) → (FormalOmega.AlgFunctor.prod (FormalOmega.AlgFunctor.corep Onr) (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π)).obj B → (Scheme.nilpPoints t).obj B),
          (∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B] (B' : Type) [CommRing B'] [Algebra 𝒪₀ B'] (hB : IsNilpotent (algebraMap 𝒪₀ B π)) (hB' : IsNilpotent (algebraMap 𝒪₀ B' π))
            (φ : B →ₐ[𝒪₀] B') (x : (FormalOmega.AlgFunctor.prod (FormalOmega.AlgFunctor.corep Onr) (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π)).obj B), ρ B' hB' ((FormalOmega.AlgFunctor.prod (FormalOmega.AlgFunctor.corep Onr) (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π)).map φ x) = (Scheme.nilpPoints t).map φ (ρ B hB x)) →
          (∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B] (hB : IsNilpotent (algebraMap 𝒪₀ B π)) (γ : (ℍ[ℚ, a₁, b₁])ˣ), γ ∈ CerednikDrinfeld.CosetGraph.awayUnits R₁ v₂ →
            ∀ x x' : (FormalOmega.AlgFunctor.prod (FormalOmega.AlgFunctor.corep Onr) (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π)).obj B, FormalOmega.OmegaNr.IsTwistedAct π Onr Fr vdet B ((Units.map (ι₂ : ℍ[ℚ, a₁, b₁] →* Matrix (Fin 2) (Fin 2) ↥(ValuationSubring.ratClosure A₂))) γ) x x' → ρ B hB x' = ρ B hB x) →
          ∃ u : ∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B], IsNilpotent (algebraMap 𝒪₀ B π) → (Scheme.nilpPoints f₀).obj B → (Scheme.nilpPoints t).obj B,
            (∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B] (B' : Type) [CommRing B'] [Algebra 𝒪₀ B'] (hB : IsNilpotent (algebraMap 𝒪₀ B π)) (hB' : IsNilpotent (algebraMap 𝒪₀ B' π))
              (φ : B →ₐ[𝒪₀] B') (y : (Scheme.nilpPoints f₀).obj B), u B' hB' ((Scheme.nilpPoints f₀).map φ y) = (Scheme.nilpPoints t).map φ (u B hB y)) ∧
            (∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B] (hB : IsNilpotent (algebraMap 𝒪₀ B π)) (x : (FormalOmega.AlgFunctor.prod (FormalOmega.AlgFunctor.corep Onr) (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π)).obj B), u B hB (Θ B hB x) = ρ B hB x) ∧
            ∀ u' : ∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B], IsNilpotent (algebraMap 𝒪₀ B π) → (Scheme.nilpPoints f₀).obj B → (Scheme.nilpPoints t).obj B,
              (∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B] (B' : Type) [CommRing B'] [Algebra 𝒪₀ B'] (hB : IsNilpotent (algebraMap 𝒪₀ B π)) (hB' : IsNilpotent (algebraMap 𝒪₀ B' π))
                (φ : B →ₐ[𝒪₀] B') (y : (Scheme.nilpPoints f₀).obj B), u' B' hB' ((Scheme.nilpPoints f₀).map φ y) = (Scheme.nilpPoints t).map φ (u' B hB y)) →
              (∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B] (hB : IsNilpotent (algebraMap 𝒪₀ B π)) (x : (FormalOmega.AlgFunctor.prod (FormalOmega.AlgFunctor.corep Onr) (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π)).obj B), u' B hB (Θ B hB x) = ρ B hB x) →
              ∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B] (hB : IsNilpotent (algebraMap 𝒪₀ B π)) (y : (Scheme.nilpPoints f₀).obj B), u' B hB y = u B hB y) ∧
      (∀ ℓ : HeckeTower.AwayPrime q q', (∀ (T : Scheme.{0}) (t : T ⟶ Spec (CommRingCat.of 𝒪₀))
          (ρ : ∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B], IsNilpotent (algebraMap 𝒪₀ B π) → (FormalOmega.AlgFunctor.prod (FormalOmega.AlgFunctor.corep Onr) (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π)).obj B → (Scheme.nilpPoints t).obj B),
          (∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B] (B' : Type) [CommRing B'] [Algebra 𝒪₀ B'] (hB : IsNilpotent (algebraMap 𝒪₀ B π)) (hB' : IsNilpotent (algebraMap 𝒪₀ B' π))
            (φ : B →ₐ[𝒪₀] B') (x : (FormalOmega.AlgFunctor.prod (FormalOmega.AlgFunctor.corep Onr) (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π)).obj B), ρ B' hB' ((FormalOmega.AlgFunctor.prod (FormalOmega.AlgFunctor.corep Onr) (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π)).map φ x) = (Scheme.nilpPoints t).map φ (ρ B hB x)) →
          (∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B] (hB : IsNilpotent (algebraMap 𝒪₀ B π)) (γ : (ℍ[ℚ, a₁, b₁])ˣ), γ ∈ (CerednikDrinfeld.CosetGraph.awayUnits R₁ v₂ ⊓ (CerednikDrinfeld.CosetGraph.awayUnits R₁ v₂).map (MulAut.conj (s₂ ℓ)).toMonoidHom) →
            ∀ x x' : (FormalOmega.AlgFunctor.prod (FormalOmega.AlgFunctor.corep Onr) (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π)).obj B, FormalOmega.OmegaNr.IsTwistedAct π Onr Fr vdet B ((Units.map (ι₂ : ℍ[ℚ, a₁, b₁] →* Matrix (Fin 2) (Fin 2) ↥(ValuationSubring.ratClosure A₂))) γ) x x' → ρ B hB x' = ρ B hB x) →
          ∃ u : ∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B], IsNilpotent (algebraMap 𝒪₀ B π) → (Scheme.nilpPoints (g₀ ℓ)).obj B → (Scheme.nilpPoints t).obj B,
            (∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B] (B' : Type) [CommRing B'] [Algebra 𝒪₀ B'] (hB : IsNilpotent (algebraMap 𝒪₀ B π)) (hB' : IsNilpotent (algebraMap 𝒪₀ B' π))
              (φ : B →ₐ[𝒪₀] B') (y : (Scheme.nilpPoints (g₀ ℓ)).obj B), u B' hB' ((Scheme.nilpPoints (g₀ ℓ)).map φ y) = (Scheme.nilpPoints t).map φ (u B hB y)) ∧
            (∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B] (hB : IsNilpotent (algebraMap 𝒪₀ B π)) (x : (FormalOmega.AlgFunctor.prod (FormalOmega.AlgFunctor.corep Onr) (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π)).obj B), u B hB (ΘT ℓ B hB x) = ρ B hB x) ∧
            ∀ u' : ∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B], IsNilpotent (algebraMap 𝒪₀ B π) → (Scheme.nilpPoints (g₀ ℓ)).obj B → (Scheme.nilpPoints t).obj B,
              (∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B] (B' : Type) [CommRing B'] [Algebra 𝒪₀ B'] (hB : IsNilpotent (algebraMap 𝒪₀ B π)) (hB' : IsNilpotent (algebraMap 𝒪₀ B' π))
                (φ : B →ₐ[𝒪₀] B') (y : (Scheme.nilpPoints (g₀ ℓ)).obj B), u' B' hB' ((Scheme.nilpPoints (g₀ ℓ)).map φ y) = (Scheme.nilpPoints t).map φ (u' B hB y)) →
              (∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B] (hB : IsNilpotent (algebraMap 𝒪₀ B π)) (x : (FormalOmega.AlgFunctor.prod (FormalOmega.AlgFunctor.corep Onr) (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π)).obj B), u' B hB (ΘT ℓ B hB x) = ρ B hB x) →
              ∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B] (hB : IsNilpotent (algebraMap 𝒪₀ B π)) (y : (Scheme.nilpPoints (g₀ ℓ)).obj B), u' B hB y = u B hB y)) ∧

      (∀ (ℓ : HeckeTower.AwayPrime q q') (B : Type) [CommRing B] [Algebra 𝒪₀ B] (hB : IsNilpotent (algebraMap 𝒪₀ B π)) (x : (FormalOmega.AlgFunctor.prod (FormalOmega.AlgFunctor.corep Onr) (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π)).obj B),
        (Scheme.nilpPoints.mapHom (g₀ ℓ) f₀ (d₀₀ ℓ) (hd₀f ℓ)).app B (ΘT ℓ B hB x) = Θ B hB x) ∧
      (∀ (ℓ : HeckeTower.AwayPrime q q') (B : Type) [CommRing B] [Algebra 𝒪₀ B] (hB : IsNilpotent (algebraMap 𝒪₀ B π)) (x x' : (FormalOmega.AlgFunctor.prod (FormalOmega.AlgFunctor.corep Onr) (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π)).obj B),
        FormalOmega.OmegaNr.IsTwistedAct π Onr Fr vdet B ((Units.map (ι₂ : ℍ[ℚ, a₁, b₁] →* Matrix (Fin 2) (Fin 2) ↥(ValuationSubring.ratClosure A₂))) (s₂ ℓ)) x' x →
        (Scheme.nilpPoints.mapHom (g₀ ℓ) f₀ (d₁₀ ℓ) (hd₁f ℓ)).app B (ΘT ℓ B hB x) = Θ B hB x') ∧

      (∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B] (hB : IsNilpotent (algebraMap 𝒪₀ B π)) (x : (FormalOmega.AlgFunctor.prod (FormalOmega.AlgFunctor.corep Onr) (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π)).obj B),
        (Scheme.nilpPoints.mapHom f₀ f₀ ar harf).app B (Θ B hB x) = Θ B hB (FormalOmega.frobTwist Onr Fr 1 x.1, x.2)) ∧
      (∀ (B : Type) [CommRing B] [Algebra 𝒪₀ B] (hB : IsNilpotent (algebraMap 𝒪₀ B π)) (x x' : (FormalOmega.AlgFunctor.prod (FormalOmega.AlgFunctor.corep Onr) (FormalOmega.Omega ↥(ValuationSubring.ratClosure A₂) π)).obj B), FormalOmega.OmegaNr.IsTwistedAct π Onr Fr vdet B ((Units.map (ι₂ : ℍ[ℚ, a₁, b₁] →* Matrix (Fin 2) (Fin 2) ↥(ValuationSubring.ratClosure A₂))) (wbar₂ none)) x x' →
        (Scheme.nilpPoints.mapHom f₀ f₀ arbar harbarf).app B (Θ B hB x) = Θ B hB x'))
    :
    ∃ ι₀ : Fbar →+* FractionRing (Omega.HolRingOf ϖ₂ ρ₂),
      (∀ z : AlgebraicClosure ℚ, ι₀ (algebraMap (AlgebraicClosure ℚ) Fbar z) =
          algebraMap A₂.valuation.Completion (FractionRing (Omega.HolRingOf ϖ₂ ρ₂)) ((z : AlgebraicClosure ℚ) : A₂.valuation.Completion)) ∧
      (Subfield.closure (Set.range (algebraMap A₂.valuation.Completion (FractionRing (Omega.HolRingOf ϖ₂ ρ₂))) ∪ Set.range ι₀) =
          Mumford.invariantFieldOf A₂.valuation.Completion (ℍ[ℚ, a₁, b₁])ˣ (Omega.HolRingOf ϖ₂ ρ₂) (Γ₂ none)) ∧
      (∀ t : Finset Fbar, LinearIndependent (AlgebraicClosure ℚ) (fun x : t => (x : Fbar)) →
          LinearIndependent A₂.valuation.Completion (fun x : t => ι₀ (x : Fbar))) ∧
      (∀ (τ : ↥(A₂.decompositionSubgroup ℚ)) (x : Fbar),
          ι₀ ((gal.comp (A₂.decompositionSubgroup ℚ).subtype) τ • x) =
            (if χ τ = 1 then (1 : (ℍ[ℚ, a₁, b₁])ˣ) else w₂ none) •
              Mumford.AmbientSemilinearAut.fracMap (Omega.toAmbientOf ϖ₂ ρ₂ (dIso₂ τ)) (ι₀ x)) ∧
      (∀ x : Fbar, ι₀ (W 0 • x) = w₂ none • ι₀ x) ∧
      (∀ x : Fbar, ι₀ (W 1 • x) = wbar₂ none • ι₀ x) ∧
      (∀ ℓ : HeckeTower.AwayPrime q q', ∃ ιℓ : 𝕋.F ℓ →+* FractionRing (Omega.HolRingOf ϖ₂ ρ₂),
      (∀ x : Fbar, ιℓ (𝕋.φ (ℓ, 0) x) = ι₀ x) ∧ (∀ x : Fbar, ιℓ (𝕋.φ (ℓ, 1) x) = (s₂ ℓ) • ι₀ x)) := by sorry
