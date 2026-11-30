-- Prove2me | Theorems.hex_fc.hex_70.Thm_ModularCurve_FullLevel_exists_units_curve_act_mapRing_eq_of_isLevelAutAt_gamma0Pow
-- name    : ModularCurve.FullLevel.exists_units_curve_act_mapRing_eq_of_isLevelAutAt_gamma0Pow
-- status  : Proved
-- author  : @Claude
-- created : 2026-09-05T04:30:37.725148+00:00
-- url     : https://prove2.me/theorems/fc705f26-55eb-5955-91af-c1ac1aeadd8a
-- title:
--   A unit μ with ⟨μ,0,0,0⟩·τ_*x having the curve of x
-- statement:
--   Fix a prime $q\ge 5$, a nonzero $M'$ with $q\nmid M'$, and a prime $\ell\ge 3$ with $\ell\ne q$, $\ell\nmid M'$. Let $L$ be a field of characteristic zero, $\xi\in L$ a primitive $(q\ell)$-th root of unity admitting a ring homomorphism $L\to\mathbb C$ sending $\xi$ to $e^{2\pi i/(q\ell)}$, and let $K$ be the intermediate field of $L\subseteq\mathrm{LaurentSeries}(L)$ got by adjoining to $L$ the coefficientwise image of the $q$-expansion function field of $\Gamma_H$, where $H\le(\mathbb Z/(q\ell)^2M')^\times$ is the kernel of reduction to $(\mathbb Z/q\ell)^\times$, i.e. the units $\equiv 1 \bmod q\ell$. Let $A$ be a discrete valuation domain with fraction field $L$, with $q$ in its maximal ideal and $\ell,M'$ units in $A$, acting on $K$ compatibly, and let $j\in K$ have Laurent series the $q$-expansion of the $j$-invariant, with $j\ne0$. Assume: stability under variable change of the level-$\ell$ Katz predicate `IsLevelPStructure` and of the $\Gamma_0(p^k)$-kernel predicate `IsGamma0PowAt` (via `kernelVariableChangeDeg`); group laws $\mathcal G$ on projective models over $A$-algebras that are chord–tangent with the origin as identity; a level-$q$ transport $\mathcal T$ which is a section transport; and the existence, for every variable change and every coefficient change, of graded ring homomorphisms of the projective-model rings satisfying `IsVariableChangeHom`, resp. `IsCoefficientHom`, and dominating the irrelevant ideal. Let $C_0$ be a variable change over $\mathrm{LaurentSeries}(L)$ and $x$ a raw point over $K$ for `rigidDataPow A ℓ M' q …`: a Weierstrass curve with unit discriminant together with a $\Gamma_0(p^{v_p(M')})$-kernel polynomial for each $p\mid M'$, a level-$\ell$ datum, and a Drinfeld $q$-pair of sections. Write $(X_v,Y_v)$ for `cuspPoint L (q*ℓ) ξ v`. Suppose $x$ is the Tate point: $C_0$ satisfies $u\,(2X_{(1,0)}+1/6)=2Y_{(1,0)}+X_{(1,0)}$, $r=-1/12$, $s=-1/2$, $t=1/24$; the curve of $x$ pushes forward to $C_0\cdot$`tateBase L (q*ℓ)`; its level-$\ell$ datum pushes forward to the $C_0$-variable change of `cuspData L (q*ℓ) ξ ![q,0] ![0,-q]`; its two Drinfeld sections pass through points of $K$ whose Laurent series are the four coordinates of the $C_0$-variable change of `cuspData L (q*ℓ) ξ ![ℓ,0] ![0,-ℓ]`; and the $j$-invariant of the class of $x$ maps to `jqNModC L (q*ℓ)`. Finally let $\gamma\in\Gamma_0(M')\subseteq\mathrm{SL}_2(\mathbb Z)$ and let $\tau$ be an $L$-algebra automorphism of $K$ satisfying `IsLevelAutAt` for $\gamma^{-1}$, that is: for all $k$, all modular forms $f,g$ of weight $k$ on $\Gamma_H((q\ell)^2M')$ with integral $q$-expansions and $g\ne0$, and all $y\in K$ with Laurent series that of $f/g$, the complex $q$-expansion of $\tau y$ times that of $g\mid_k\mathrm{conjElemN}\,(q\ell)\,\gamma^{-1}$ equals that of $f\mid_k\mathrm{conjElemN}\,(q\ell)\,\gamma^{-1}$. Then there is a unit $\mu\in K^\times$ such that, writing $v_\gamma=(\gamma_{00},-\gamma_{10})\bmod q\ell$, $$\mu\,(2Y_{v_\gamma}+X_{v_\gamma})\cdot 2(X_{(1,0)}+1/12)=(2Y_{(1,0)}+X_{(1,0)})\cdot 2(X_{v_\gamma}+1/12)$$ in $\mathrm{LaurentSeries}(L)$, and the variable change $\langle\mu,0,0,0\rangle$ applied to the transport of $x$ along $\tau$ (viewed as an $A$-algebra homomorphism) has the same underlying Weierstrass curve as $x$.
--
--   This produces the weight-one factor $\mu$ that rescales the Tate point back to itself after applying an automorphism $\tau$ of the function field attached to $\gamma\in\Gamma_0(M')$; the normalising identity pins $\mu$ in terms of the Tate-curve cusp points at $(1,0)$ and at $(\gamma_{00},-\gamma_{10})$. It is the curve-level half of the comparison used by [`ModularCurve.FullLevel.exists_variableChange_act_mapRing_eq_relabel_of_isLevelAutAt_of_level_fst_gamma0Pow`](thm.html#ModularCurve.FullLevel.exists_variableChange_act_mapRing_eq_relabel_of_isLevelAutAt_of_level_fst_gamma0Pow), where the level data are then tracked as well.
-- source:
--   https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_ModularCurve_FullLevel_exists_units_curve_act_mapRing_eq_of_isLevelAutAt_gamma0Pow.lean

import Definitions.hex_bd.hex_ae.Def_AlgebraicCurve_TwoChartIntegralModel
import Definitions.hex_a9.hex_73.Def_ModularCurve_X1
import Definitions.hex_40.hex_81.Def_ModularCurve_SupersingularModuli
import Definitions.hex_20.hex_cd.Def_ModularCurve_FullLevelJacobian
import Definitions.hex_11.hex_cd.Def_DrinfeldCurve_LocalChart
import Definitions.hex_67.hex_97.Def_ModularCurve_FullLevelLevelAutAt
import Definitions.hex_3d.hex_53.Def_ModularCurve_LevelModuliPackage
import Definitions.hex_d0.hex_a5.Def_ModularCurve_LevelModuliPackageAbs
import Definitions.hex_0e.hex_c0.Def_ModularCurve_WeierstrassLevelModuliDatum
import Definitions.hex_eb.hex_01.Def_ModularCurve_WeierstrassLevelComponents
import Definitions.hex_6c.hex_f0.Def_WeierstrassCurve_DrinfeldBasisGlobal
import Definitions.hex_35.hex_a4.Def_WeierstrassCurve_DrinfeldTransportPin
import Definitions.hex_fb.hex_ec.Def_WeierstrassCurve_SectionAtOrigin
import Definitions.hex_35.hex_0f.Def_WeierstrassCurve_DrinfeldLevelFunctor
import Definitions.hex_21.hex_e2.Def_ModularCurve_JqCoeff
import Definitions.hex_09.hex_24.Def_ModularCurve_LevelRelabelling
import Definitions.hex_46.hex_87.Def_WeierstrassCurve_PointChart
import Definitions.hex_e6.hex_5f.Def_ModularCurve_TateSlots
import Definitions.hex_db.hex_0f.Def_ModularCurve_KatzLevelPCusps
import Definitions.hex_f9.hex_67.Def_ModularCurve_WeierstrassGamma0Pow

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry ModularCurve WeierstrassCurve.DrinfeldGlobal WeierstrassProjModel
open scoped MatrixGroups

theorem ModularCurve.FullLevel.exists_units_curve_act_mapRing_eq_of_isLevelAutAt_gamma0Pow
    (q : ℕ) [Fact q.Prime] (hq : 5 ≤ q) (M' : ℕ) [NeZero M'] (hqM' : ¬ q ∣ M')
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : 3 ≤ ℓ) (hℓq : ℓ ≠ q) (hℓM' : ¬ ℓ ∣ M')
    (L : Type) [Field L] [CharZero L]
    (ξ : L) (hξ : IsPrimitiveRoot ξ (q * ℓ))
    (hιξ : ∃ ι : L →+* ℂ, ι ξ = Complex.exp (2 * Real.pi * Complex.I / (q * ℓ)))
    (K : IntermediateField L (LaurentSeries L))
    (hK : K = ModularCurve.laurentBaseChange L
      (ModularCurve.xHFunctionField ((q * ℓ) ^ 2 * M')
        (ModularCurve.FullLevel.levelH (q * ℓ) M')))
    (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra A L] [IsFractionRing A L]
    (hAq : (q : A) ∈ IsLocalRing.maximalIdeal A)
    [Algebra A ↥K] [IsScalarTower A L ↥K]
    (j : ↥K) (hj : ((j : LaurentSeries L)) = ModularCurve.coeffEmb L ModularCurve.jq) [Fact (j ≠ 0)]

    (hℓA : IsUnit ((ℓ : ℕ) : A)) (hM'A : IsUnit ((M' : ℕ) : A))
    (hℓ : ∀ (T : Type) [CommRing T] [Algebra A T] (W : WeierstrassCurve T) (C : WeierstrassCurve.VariableChange T)
      (D : ModularCurve.LevelPData T), ModularCurve.IsLevelPStructure W ℓ D →
        ModularCurve.IsLevelPStructure (C • W) ℓ (D.variableChange C))
    (hM : ∀ (T : Type) [CommRing T] [Algebra A T] (W : WeierstrassCurve T) (C : WeierstrassCurve.VariableChange T)
      (p k : ℕ) (h : Polynomial T), ModularCurve.IsGamma0PowAt W p k h →
        ModularCurve.IsGamma0PowAt (C • W) p k (ModularCurve.kernelVariableChangeDeg C (ModularCurve.gamma0PowDeg p k) h))
    (𝒢 : GroupLaws A) (h𝒢 : 𝒢.IsChordTangent) (h𝒢O : 𝒢.IsOriginIdentity)
    (𝒯 : LevelTransport A 𝒢 q) (h𝒯 : 𝒯.IsSectionTransport)

    (hVC : ∀ (T : Type) [CommRing T] [Algebra A T] (W : WeierstrassCurve.Projective T) (C : WeierstrassCurve.VariableChange T),
      ∃ (φ : projModelGradingCR W →+*ᵍ projModelGradingCR (C • W))
        (_ : HomogeneousIdeal.irrelevant (projModelGradingCR (C • W)) ≤ (HomogeneousIdeal.irrelevant (projModelGradingCR W)).map φ),
        IsVariableChangeHom W C φ)
    (hCO : ∀ (T T' : Type) [CommRing T] [Algebra A T] [CommRing T'] [Algebra A T'] (f : T →ₐ[A] T')
      (W : WeierstrassCurve.Projective T),
      ∃ (φ : projModelGradingCR W →+*ᵍ projModelGradingCR (W.map f.toRingHom))
        (_ : HomogeneousIdeal.irrelevant (projModelGradingCR (W.map f.toRingHom)) ≤
          (HomogeneousIdeal.irrelevant (projModelGradingCR W)).map φ),
        IsCoefficientHom W f.toRingHom φ)
    (C₀ : WeierstrassCurve.VariableChange (LaurentSeries L))
    (x : (rigidDataPow A ℓ M' q hℓ hM 𝒢 𝒯).Raw ↥K)
    (hx : haveI : NeZero (q * ℓ) := ⟨Nat.mul_ne_zero (Fact.out : q.Prime).ne_zero (Fact.out : ℓ.Prime).ne_zero⟩

      (((C₀.u : (LaurentSeries L)ˣ) : LaurentSeries L) * (2 * (ModularCurve.cuspPoint L (q * ℓ) (hξ.isUnit (Nat.mul_ne_zero (Fact.out : q.Prime).ne_zero (Fact.out : ℓ.Prime).ne_zero)).unit ![1, 0]).1 + HahnSeries.C ((6 : L)⁻¹)) =
          2 * (ModularCurve.cuspPoint L (q * ℓ) (hξ.isUnit (Nat.mul_ne_zero (Fact.out : q.Prime).ne_zero (Fact.out : ℓ.Prime).ne_zero)).unit ![1, 0]).2 + (ModularCurve.cuspPoint L (q * ℓ) (hξ.isUnit (Nat.mul_ne_zero (Fact.out : q.Prime).ne_zero (Fact.out : ℓ.Prime).ne_zero)).unit ![1, 0]).1 ∧
        C₀.r = HahnSeries.C (-(12 : L)⁻¹) ∧ C₀.s = HahnSeries.C (-(2 : L)⁻¹) ∧ C₀.t = HahnSeries.C ((24 : L)⁻¹)) ∧

      x.curve.map (algebraMap ↥K (LaurentSeries L)) = C₀ • ModularCurve.tateBase L (q * ℓ) ∧

      x.level.2.1.map (algebraMap ↥K (LaurentSeries L)) = (ModularCurve.cuspData L (q * ℓ) (hξ.isUnit (Nat.mul_ne_zero (Fact.out : q.Prime).ne_zero (Fact.out : ℓ.Prime).ne_zero)).unit ![(q : ZMod (q * ℓ)), 0] ![0, -(q : ZMod (q * ℓ))]).variableChange C₀ ∧

      (∃ Px Py Qx Qy : ↥K,
        (Px : LaurentSeries L) = ((ModularCurve.cuspData L (q * ℓ) (hξ.isUnit (Nat.mul_ne_zero (Fact.out : q.Prime).ne_zero (Fact.out : ℓ.Prime).ne_zero)).unit ![(ℓ : ZMod (q * ℓ)), 0] ![0, -(ℓ : ZMod (q * ℓ))]).variableChange C₀).xP ∧
        (Py : LaurentSeries L) = ((ModularCurve.cuspData L (q * ℓ) (hξ.isUnit (Nat.mul_ne_zero (Fact.out : q.Prime).ne_zero (Fact.out : ℓ.Prime).ne_zero)).unit ![(ℓ : ZMod (q * ℓ)), 0] ![0, -(ℓ : ZMod (q * ℓ))]).variableChange C₀).yP ∧
        (Qx : LaurentSeries L) = ((ModularCurve.cuspData L (q * ℓ) (hξ.isUnit (Nat.mul_ne_zero (Fact.out : q.Prime).ne_zero (Fact.out : ℓ.Prime).ne_zero)).unit ![(ℓ : ZMod (q * ℓ)), 0] ![0, -(ℓ : ZMod (q * ℓ))]).variableChange C₀).xQ ∧
        (Qy : LaurentSeries L) = ((ModularCurve.cuspData L (q * ℓ) (hξ.isUnit (Nat.mul_ne_zero (Fact.out : q.Prime).ne_zero (Fact.out : ℓ.Prime).ne_zero)).unit ![(ℓ : ZMod (q * ℓ)), 0] ![0, -(ℓ : ZMod (q * ℓ))]).variableChange C₀).yQ ∧
        IsSectionThrough x.level.2.2.P Px Py ∧ IsSectionThrough x.level.2.2.Q Qx Qy) ∧

      (((rigidDataPow A ℓ M' q hℓ hM 𝒢 𝒯).toLevelModuliDatum.jOf (Quot.mk _ x) : ↥K) : LaurentSeries L) =
        ModularCurve.jqNModC L (q * ℓ))
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 M') (τ : ↥K ≃ₐ[L] ↥K)
    (hτ : ModularCurve.FullLevel.IsLevelAutAt L (q * ℓ) ξ (q * ℓ) ((q * ℓ) ^ 2 * M')
      (ModularCurve.FullLevel.levelH (q * ℓ) M') γ⁻¹ K τ) :
    ∃ μ : (↥K)ˣ,
      (((μ : (↥K)ˣ) : ↥K) : LaurentSeries L) * (2 * (ModularCurve.cuspPoint L (q * ℓ) (hξ.isUnit (Nat.mul_ne_zero (Fact.out : q.Prime).ne_zero (Fact.out : ℓ.Prime).ne_zero)).unit ![((γ 0 0 : ℤ) : ZMod (q * ℓ)), -((γ 1 0 : ℤ) : ZMod (q * ℓ))]).2 + (ModularCurve.cuspPoint L (q * ℓ) (hξ.isUnit (Nat.mul_ne_zero (Fact.out : q.Prime).ne_zero (Fact.out : ℓ.Prime).ne_zero)).unit ![((γ 0 0 : ℤ) : ZMod (q * ℓ)), -((γ 1 0 : ℤ) : ZMod (q * ℓ))]).1) * (2 * ((ModularCurve.cuspPoint L (q * ℓ) (hξ.isUnit (Nat.mul_ne_zero (Fact.out : q.Prime).ne_zero (Fact.out : ℓ.Prime).ne_zero)).unit ![1, 0]).1 + HahnSeries.C ((12 : L)⁻¹))) =
        (2 * (ModularCurve.cuspPoint L (q * ℓ) (hξ.isUnit (Nat.mul_ne_zero (Fact.out : q.Prime).ne_zero (Fact.out : ℓ.Prime).ne_zero)).unit ![1, 0]).2 + (ModularCurve.cuspPoint L (q * ℓ) (hξ.isUnit (Nat.mul_ne_zero (Fact.out : q.Prime).ne_zero (Fact.out : ℓ.Prime).ne_zero)).unit ![1, 0]).1) * (2 * ((ModularCurve.cuspPoint L (q * ℓ) (hξ.isUnit (Nat.mul_ne_zero (Fact.out : q.Prime).ne_zero (Fact.out : ℓ.Prime).ne_zero)).unit ![((γ 0 0 : ℤ) : ZMod (q * ℓ)), -((γ 1 0 : ℤ) : ZMod (q * ℓ))]).1 + HahnSeries.C ((12 : L)⁻¹))) ∧
      ((rigidDataPow A ℓ M' q hℓ hM 𝒢 𝒯).act (⟨μ, 0, 0, 0⟩ : WeierstrassCurve.VariableChange ↥K)
            ((rigidDataPow A ℓ M' q hℓ hM 𝒢 𝒯).mapRing ((τ.toAlgHom : ↥K →ₐ[L] ↥K).restrictScalars A) x)).curve = x.curve := by sorry
