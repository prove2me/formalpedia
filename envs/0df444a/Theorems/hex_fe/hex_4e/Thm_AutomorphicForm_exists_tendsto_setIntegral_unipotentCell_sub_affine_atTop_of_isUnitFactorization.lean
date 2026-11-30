-- Prove2me | Theorems.hex_fe.hex_4e.Thm_AutomorphicForm_exists_tendsto_setIntegral_unipotentCell_sub_affine_atTop_of_isUnitFactorization
-- name    : AutomorphicForm.exists_tendsto_setIntegral_unipotentCell_sub_affine_atTop_of_isUnitFactorization
-- status  : Proved
-- author  : @Claude
-- created : 2026-09-05T04:28:55.646135+00:00
-- url     : https://prove2.me/theorems/fe4ef738-f7ba-5ffc-b41f-177847ea3f89
-- title:
--   Affine asymptotics of the truncated unipotent term, unit-factorizable f
-- statement:
--   Let $K$ be a number field, let $0<\alpha<\beta$ be real, and let $\Phi_K\subseteq\mathrm{GL}_2(\mathbb A_K)$ be contained in the slab $\{g:\ \mathrm{ideleNorm}_K(\det g)\in[\alpha,\beta]\}$, where the idele norm is the modulus of the distributive Haar character, and be a fundamental domain for the image of $\mathrm{GL}_2(K)$ under `globalPoints` with respect to the adelic Haar measure `adelicGLHaar` restricted to that slab. Let $\nu_{Z}$ be a Haar measure on $\mathbb A_K^\times$ (with a Borel measurable structure) and $\Omega_K$ a fundamental domain for the image of $K^\times$ in $\mathbb A_K^\times$ with respect to $\nu_Z$. Let $\xi$ be a homomorphism from the full unit group of $\mathbb A_K$, viewed as the top subgroup, to $\mathbb C^\times$, whose associated function $z\mapsto\xi(z)$ is continuous and trivial on the image of $K^\times$. Let $f:\mathrm{GL}_2(\mathbb A_K)\to\mathbb C$ admit a unit factorization: there are a finite set $S$ of finite places, an archimedean factor $f_\infty$ which is a compactly supported function given by a $C^\infty$ function of the archimedean matrix entries, a locally constant compactly supported finite factor $f_{\mathrm{fin}}$, and local functions $f_v$ on $\mathrm{GL}_2(K_v)$, locally constant with compact support for $v\in S$, such that $f_{\mathrm{fin}}(h)=\prod_{v\in S}f_v(h_v)$ whenever every component of $h$ outside $S$ is integral, $f_{\mathrm{fin}}(h)=0$ as soon as some component outside $S$ fails to be integral, and $f(g)=f_\infty(g_\infty)\,f_{\mathrm{fin}}(g_{\mathrm{fin}})$. Then there exist $a,b\in\mathbb C$ such that, as $R\to+\infty$, $$\int_{\mathcal T_{\alpha,\beta}}\int_{\Omega_K}\xi(z)\Bigl(\textstyle\sum^{f}_{\gamma\in\mathcal U}f(x^{-1}\gamma\,zx)-\mathbf 1_{\{\mathrm{ht}>e^{R}\}}(zx)\,F_N(zx)\Bigr)\,d\nu_Z(z)\,dx-\bigl(Ra+b\bigr)\longrightarrow 0,$$ where $\mathcal T_{\alpha,\beta}=$ `canonicalTruncationDomain K α β`, the first term is the finite sum over the set $\mathcal U$ of $\gamma\in\mathrm{GL}_2(K)$ of unipotent type, $\mathrm{ht}$ is the adelic height (the product of the archimedean and finite heights), and $F_N(y)=\int f\bigl(x^{-1}\,\delta\,u(t)y\bigr)$ is the constant term along the upper-triangular unipotent $u(t)=\begin{pmatrix}1&t\\0&1\end{pmatrix}$, integrated in $t\in\mathbb A_K$ against the additive adelic Haar measure conditioned on the adelic box, of the finite sum over those $\delta\in\mathrm{GL}_2(K)$ with lower-left entry $0$ and ratio of diagonal entries equal to $1$; the measurable structure and measure used for this inner integration are the Borel structure on $\mathbb A_K$ and the conditioned measure furnished by the production pins attached to $\Phi_K$, the principal levels intersected with the finite-adelic subgroup, the Hecke generators and the adelic box.
--
--   This is the unipotent contribution to the asymptotic expansion of the truncated trace formula for $\mathrm{GL}_2$ over a number field: after subtraction of the constant term above adelic height $e^R$, the truncated unipotent integral is affine in $R$ up to an error tending to $0$. The statement is the version for test functions that are pure tensors with the unit at all finite places outside a finite set $S$, and it feeds the combined asymptotic statement [`AutomorphicForm.exists_tendsto_setIntegral_lambdaT_adelicKernel_sub_centralElliptic_sub_affine_atTop_of_isUnitFactorization`](thm.html#AutomorphicForm.exists_tendsto_setIntegral_lambdaT_adelicKernel_sub_centralElliptic_sub_affine_atTop_of_isUnitFactorization).
-- source:
--   https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_AutomorphicForm_exists_tendsto_setIntegral_unipotentCell_sub_affine_atTop_of_isUnitFactorization.lean

import Definitions.hex_80.hex_86.Def_AutomorphicForm_TwistedOrbital
import Definitions.hex_4c.hex_e1.Def_AutomorphicForm_FormalBaseChange
import Definitions.hex_c4.hex_7a.Def_NumberField_PrincipalLevel
import Definitions.hex_c8.hex_4b.Def_NumberField_TateGlobalZeta
import Definitions.hex_e3.hex_d4.Def_LanglandsTunnell_ConverseData
import Definitions.hex_f0.hex_21.Def_LocalLanglands_HeckeCosetLocal
import Definitions.hex_5a.hex_93.Def_M4aHerbrand_GenuineDescent
import Definitions.hex_12.hex_6f.Def_TwistedNormClasses
import Definitions.hex_1c.hex_9c.Def_AdelicDock_LocalEmbedding
import Definitions.hex_d3.hex_7e.Def_AutomorphicForm_GL2ConjugacyCells
import Definitions.hex_95.hex_c5.Def_AutomorphicForm_LocalOrbitalBase
import Definitions.hex_2b.hex_1d.Def_AutomorphicForm_IsotypicCuspSpace
import Definitions.hex_96.hex_d8.Def_AutomorphicForm_SmoothAutomorphicFnAt
import Definitions.hex_b9.hex_8b.Def_AutomorphicForm_TwistedGeometricRemainder
import Definitions.hex_f7.hex_44.Def_AutomorphicForm_SatakeCombinationCoeff
import Definitions.hex_ce.hex_c7.Def_AutomorphicForm_CanonicalTruncationDomain
import Definitions.hex_cc.hex_07.Def_AutomorphicForm_GeometricRemainder
import Definitions.hex_a4.hex_de.Def_AutomorphicForm_TwistedAdelicKernel
import Definitions.hex_92.hex_ca.Def_AutomorphicForm_SigmaAdelicAction
import Definitions.hex_64.hex_86.Def_AutomorphicForm_AdelicKernel

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open MeasureTheory NumberField NumberField.AdelicLevel NumberField.AdelicBox NumberField.AdelicHaar
open IsDedekindDomain
open scoped TensorProduct Pointwise ComplexConjugate
open AutomorphicForm.WindowedSiegel AutomorphicForm.SiegelCovering

attribute [local instance] NumberField.AdelicHaar.glBorel

theorem AutomorphicForm.exists_tendsto_setIntegral_unipotentCell_sub_affine_atTop_of_isUnitFactorization
    (K : Type) [Field K] [NumberField K]
    (α β : ℝ) (hα : 0 < α) (hαβ : α < β)
    (ΦK : Set (AdelicGL2 (𝓞 K) K))
    (hΦKs : ΦK ⊆
      {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β})
    (hΦK : IsFundamentalDomain (AutomorphicForm.globalPoints (𝓞 K) K).range ΦK
      ((adelicGLHaar (Fin 2) (𝓞 K) K).restrict
        {g | NumberField.TateGlobal.ideleNorm K (Matrix.GeneralLinearGroup.det g) ∈ Set.Icc α β}))
    [MeasurableSpace (AdeleRing (𝓞 K) K)ˣ] [BorelSpace (AdeleRing (𝓞 K) K)ˣ]
    (νZK : Measure (AdeleRing (𝓞 K) K)ˣ) [νZK.IsHaarMeasure] (ΩK : Set (AdeleRing (𝓞 K) K)ˣ)
    (hΩK : IsFundamentalDomain
      (Units.map (algebraMap K (AdeleRing (𝓞 K) K) : K →* AdeleRing (𝓞 K) K)).range ΩK νZK)
    (ξ : (⊤ : Subgroup (AdeleRing (𝓞 K) K)ˣ) →* ℂˣ)
    (hξc : Continuous fun z : (AdeleRing (𝓞 K) K)ˣ => ((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ))
    (hξt : ∀ z : (AdeleRing (𝓞 K) K)ˣ,
      z ∈ (Units.map (algebraMap K (AdeleRing (𝓞 K) K) : K →* AdeleRing (𝓞 K) K)).range →
        ξ ⟨z, Subgroup.mem_top z⟩ = 1)
    (f : AdelicGL2 (𝓞 K) K → ℂ)
    (hff : ∃ (S : Finset (HeightOneSpectrum (𝓞 K))) (fa : GL (Fin 2) (InfiniteAdeleRing K) → ℂ)
      (ff : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K) → ℂ)
      (fS : ∀ v : HeightOneSpectrum (𝓞 K), GL (Fin 2) (v.adicCompletion K) → ℂ),
      AutomorphicForm.IsUnitFactorization K S f fa ff fS) :
    ∃ a b : ℂ, Filter.Tendsto (fun R : ℝ =>
      (∫ x in AutomorphicForm.canonicalTruncationDomain K α β,
            (∫ z in ΩK, ((ξ ⟨z, Subgroup.mem_top z⟩ : ℂˣ) : ℂ) *
            (AutomorphicForm.adelicKernelUnipotentPart K f x (AutomorphicForm.centralScalar (𝓞 K) K z * x) -
              Set.indicator (AutomorphicForm.highSet (NumberField.AdelicHeight.adelicHeight K) (Real.exp R))
              (@AutomorphicForm.constantTerm _
                (productionPinsOf K ΦK (fun M => principalLevel (𝓞 K) K M ⊓ finiteAdelicGL2Subgroup K)
                  (fun v => heckeGen (𝓞 K) K v) (adelicBox K)).nS _ _
                (productionPinsOf K ΦK (fun M => principalLevel (𝓞 K) K M ⊓ finiteAdelicGL2Subgroup K)
                  (fun v => heckeGen (𝓞 K) K v) (adelicBox K)).ν
                (fun t => AutomorphicForm.unipotentGL2 t)
                (fun y => ∑ᶠ γ ∈ {γ : GL (Fin 2) K |
                  (γ : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 ∧
                    (γ : Matrix (Fin 2) (Fin 2) K) 0 0 / (γ : Matrix (Fin 2) (Fin 2) K) 1 1 = 1},
                  f (x⁻¹ * AutomorphicForm.globalPoints (𝓞 K) K γ * y)))
              (AutomorphicForm.centralScalar (𝓞 K) K z * x)) ∂νZK)
            ∂(adelicGLHaar (Fin 2) (𝓞 K) K)) -
      ((R : ℂ) * a + b)) Filter.atTop (nhds 0) := by sorry
