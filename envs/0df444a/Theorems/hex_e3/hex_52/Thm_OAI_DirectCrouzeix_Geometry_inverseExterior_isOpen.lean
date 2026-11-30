-- Prove2me | Theorems.hex_e3.hex_52.Thm_OAI_DirectCrouzeix_Geometry_inverseExterior_isOpen
-- name    : OAI.DirectCrouzeix.Geometry.inverseExterior_isOpen
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T06:29:31.895462+00:00
-- url     : https://prove2.me/theorems/e3527a49-2910-4b59-8a88-a59a7d8b4d6f
-- title:
--   The inverted exterior of a compact sublevel set is open
-- statement:
--   Let $f:\mathbb{C}\to\mathbb{R}$ be a function and let $a\in\mathbb{C}$. The *inverted exterior* of $f$ about $a$ is the set
--
--   $$
--   U_f(a)=\{0\}\cup\Bigl\{w\in\mathbb{C}\setminus\{0\}:\ f\Bigl(a+\frac1w\Bigr)>1\Bigr\}.
--   $$
--
--   It is the image of the superlevel region $\{z\neq a:\ f(z)>1\}$ under the inversion $z\mapsto1/(z-a)$, with the point at infinity represented by $w=0$.
--
--   **Theorem.** Suppose that $f$ is continuous and that the sublevel set $\{z\in\mathbb{C}:\ f(z)\le1\}$ is compact. Then for every $a\in\mathbb{C}$ the set $U_f(a)$ is an open subset of $\mathbb{C}$.
--
--   Inverting about a point $a$ turns the unbounded exterior of a compact region into a neighbourhood of $0$, so that tools for planar domains such as the Riemann mapping theorem can be applied to exteriors. Openness is the first of the properties needed for this.
--
--   **Formalization Note** The inverted exterior is `inverseExterior f a`, defined as the set of $w$ with `w = 0 ∨ 1 < f (a + w⁻¹)`; since the first alternative already covers $w=0$, Lean's convention that the inverse of $0$ is $0$ plays no role.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/DirectCrouzeix/InverseExterior.lean#L48-L76

import Mathlib
import Definitions.hex_10.hex_69.Def_DirectCrouzeix
import Definitions.hex_52.hex_ec.Def_OAI_Analysis_DirectCrouzeix_PositiveBlocks
import Definitions.hex_b9.hex_37.Def_OAI_Analysis_DirectCrouzeix_Resolvent
import Definitions.hex_1a.hex_62.Def_OAI_Analysis_DirectCrouzeix_PolynomialCalculus
import Definitions.hex_b8.hex_03.Def_OAI_Analysis_DirectCrouzeix_HilbertSchmidt
import Definitions.hex_3e.hex_43.Def_OAI_Analysis_DirectCrouzeix_SingularPairs
import Definitions.hex_29.hex_32.Def_OAI_Analysis_DirectCrouzeix_Sharpness
import Definitions.hex_70.hex_77.Def_OAI_Analysis_DirectCrouzeix_CircleFourier
import Definitions.hex_0f.hex_15.Def_OAI_Analysis_DirectCrouzeix_BoundaryEnergy
import Definitions.hex_d8.hex_d4.Def_OAI_Analysis_DirectCrouzeix_PolynomialEnergy
import Definitions.hex_3c.hex_a5.Def_OAI_Analysis_DirectCrouzeix_CompactIntegrals
import Definitions.hex_bf.hex_61.Def_OAI_Analysis_DirectCrouzeix_DividedDifferences
import Definitions.hex_2d.hex_d7.Def_OAI_Analysis_DirectCrouzeix_TaylorFourier
import Definitions.hex_4d.hex_1c.Def_OAI_Analysis_DirectCrouzeix_FaberPolynomials
import Definitions.hex_94.hex_ff.Def_OAI_Analysis_DirectCrouzeix_BoundaryKernel
import Definitions.hex_ba.hex_9a.Def_OAI_Analysis_DirectCrouzeix_KernelContraction
import Definitions.hex_91.hex_ee.Def_OAI_Analysis_DirectCrouzeix_FaberEnergy
import Definitions.hex_b9.hex_39.Def_OAI_Analysis_DirectCrouzeix_FaberCalculus
import Definitions.hex_11.hex_a7.Def_OAI_Analysis_DirectCrouzeix_NormalFamilies
import Definitions.hex_4d.hex_22.Def_OAI_Analysis_DirectCrouzeix_ExtremalEmbedding
import Definitions.hex_04.hex_1b.Def_OAI_Analysis_DirectCrouzeix_DiskMapping
import Definitions.hex_3a.hex_9d.Def_OAI_Analysis_DirectCrouzeix_PoissonBoundary
import Definitions.hex_a6.hex_2d.Def_OAI_Analysis_DirectCrouzeix_HarmonicReflection
import Definitions.hex_c7.hex_28.Def_OAI_Analysis_DirectCrouzeix_HolomorphicReflection
import Definitions.hex_eb.hex_a8.Def_OAI_Analysis_DirectCrouzeix_ConformalCollar
import Definitions.hex_8a.hex_fb.Def_OAI_Analysis_DirectCrouzeix_AnalyticCharts
import Definitions.hex_3a.hex_e2.Def_OAI_Analysis_DirectCrouzeix_ExponentialLevels
import Definitions.hex_81.hex_d1.Def_OAI_Analysis_DirectCrouzeix_InverseExterior

open OAI OAI.DirectCrouzeix OAI.DirectCrouzeix.Geometry
open scoped Matrix Matrix.Norms.L2Operator Kronecker
open MeasureTheory Set Filter Metric
open scoped Topology Interval ENNReal NNReal ComplexConjugate
open Filter Metric Set
open scoped Topology ComplexConjugate
open Set Filter Metric
open scoped Topology ComplexConjugate
open Set Filter Metric
open scoped Topology ComplexConjugate
open Set Filter Metric
open scoped Topology ComplexConjugate

theorem OAI.DirectCrouzeix.Geometry.inverseExterior_isOpen {f : ℂ → ℝ} (hf : Continuous f)
    (hc : IsCompact {z | f z ≤ 1}) (a : ℂ) : IsOpen (inverseExterior f a) := by sorry
