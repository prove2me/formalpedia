-- Prove2me | Theorems.hex_fd.hex_51.Thm_OAI_Saxl_bandOrbitMap_nonzero
-- name    : OAI.Saxl.bandOrbitMap_nonzero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T00:18:03.218473+00:00
-- url     : https://prove2.me/theorems/fd51211a-8288-4520-a13c-5836ae0c8c29
-- title:
--   The colored band orbit map of a nonzero stabilizer-invariant map is nonzero
-- statement:
--   Let $n,a,b,k\in\mathbb{N}$. Write $[m]=\{0,1,\dots,m-1\}$ and let $S_m$ be the symmetric group on $[m]$. Let $e:[n]\to[a]\sqcup[b]$ be a bijection; it splits the $n$ positions into $a$ *left* positions $e^{-1}([a])$ and $b$ *right* positions $e^{-1}([b])$. For $h\in S_a$ and $q\in S_b$ let $h\oplus q=e^{-1}\circ(h\sqcup q)\circ e\in S_n$ be the permutation that acts as $h$ on the left positions and as $q$ on the right positions.
--
--   Let $X$ and $Y$ be complex vector spaces (of any dimension), let $\rho$ be a representation of $S_n$ on $X$, let $c:[b]\to[k]$ be a coloring of the right positions with $k$ colors, and let $F:X\to Y$ be a linear map. The *band orbit map* $\Phi=\Phi_{e,\rho,c,F}$ is the linear map from $X$ to the space of $Y$-valued functions on colorings $w:[b]\to[k]$ given by
--   $$
--   \Phi(x)(w)=\sum_{g\in S_b}\bigl[\,c\circ g^{-1}=w\,\bigr]\;F\bigl(\rho(1\oplus g^{-1})\,x\bigr),
--   $$
--   where the bracket is $1$ if the condition holds and $0$ otherwise.
--
--   Suppose that $F\neq0$ and that $F$ is invariant under the stabilizer of the coloring $c$, acting on the right positions:
--   $$
--   F\bigl(\rho(1\oplus g)\,x\bigr)=F(x)\qquad\text{for all }g\in S_b\text{ with }c\circ g=c\text{ and all }x\in X.
--   $$
--   Then $\Phi_{e,\rho,c,F}\neq0$.
--
--   The band orbit map spreads a map that is invariant under the Young subgroup $\{g\in S_b:c\circ g=c\}$ over all colorings in the $S_b$-orbit of $c$. Together with its equivariance under $S_a\times S_b$, this nonvanishing statement produces the nonzero colored family of maps that is glued with band intertwiners in the support-transfer argument for horizontal strips.
--
--   **Formalization Note** $\Phi$ is `bandOrbitMap e ρ c F` and $h\oplus q$ is `sumPerm e h q`; colorings are functions `Fin b → Fin k`, and the bracket is the value at $w$ of the basis vector `Pi.single (c ∘ g⁻¹) 1`. No finiteness of $X$ or $Y$ is assumed.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/Saxl/BandOrbit.lean#L68-L85

import Mathlib
import Definitions.hex_01.hex_35.Def_Saxl
import Definitions.hex_f6.hex_4b.Def_OAI_RepresentationTheory_Saxl_Basic
import Definitions.hex_7f.hex_00.Def_OAI_RepresentationTheory_Saxl_Polytabloid
import Definitions.hex_36.hex_a8.Def_OAI_RepresentationTheory_Saxl_SpechtSubmodule
import Definitions.hex_c5.hex_14.Def_OAI_RepresentationTheory_Saxl_SpechtDuality
import Definitions.hex_c4.hex_e4.Def_OAI_RepresentationTheory_Saxl_TableauTransport
import Definitions.hex_57.hex_4b.Def_OAI_RepresentationTheory_Saxl_StaircaseTensor
import Definitions.hex_df.hex_1f.Def_OAI_RepresentationTheory_Saxl_HighProjection
import Definitions.hex_b5.hex_6d.Def_OAI_RepresentationTheory_Saxl_CoordinateSector
import Definitions.hex_e6.hex_04.Def_OAI_RepresentationTheory_Saxl_PositionSplit
import Definitions.hex_1c.hex_54.Def_OAI_RepresentationTheory_Saxl_BandFactorization
import Definitions.hex_93.hex_df.Def_OAI_RepresentationTheory_Saxl_PathAlternation
import Definitions.hex_76.hex_82.Def_OAI_RepresentationTheory_Saxl_BandMatrices
import Definitions.hex_b2.hex_c7.Def_OAI_RepresentationTheory_Saxl_PathContraction
import Definitions.hex_e5.hex_7b.Def_OAI_RepresentationTheory_Saxl_ColumnContraction
import Definitions.hex_c6.hex_51.Def_OAI_RepresentationTheory_Saxl_BandPairing
import Definitions.hex_05.hex_56.Def_OAI_RepresentationTheory_Saxl_CyclicSector
import Definitions.hex_7f.hex_c3.Def_OAI_RepresentationTheory_Saxl_BandSupport
import Definitions.hex_8b.hex_45.Def_OAI_RepresentationTheory_Saxl_ShapeRigidity
import Definitions.hex_3d.hex_b6.Def_OAI_RepresentationTheory_Saxl_SpechtClassification
import Definitions.hex_98.hex_fb.Def_OAI_RepresentationTheory_Saxl_SupportSeparation
import Definitions.hex_41.hex_03.Def_OAI_RepresentationTheory_Saxl_PositionTensor
import Definitions.hex_5b.hex_17.Def_OAI_RepresentationTheory_Saxl_BandOrbit

open OAI OAI.Saxl
open scoped TensorProduct
universe uX uY

theorem OAI.Saxl.bandOrbitMap_nonzero {n a b k : ℕ} {X : Type uX} {Y : Type uY}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (e : Fin n ≃ Fin a ⊕ Fin b) (ρ : Representation ℂ (Equiv.Perm (Fin n)) X)
    (c : Fin b → Fin k) (F : X →ₗ[ℂ] Y) (hF0 : F ≠ 0)
    (hF : ∀ g : Equiv.Perm (Fin b), c ∘ g = c → ∀ x, F (ρ (sumPerm e 1 g) x) = F x) :
    bandOrbitMap e ρ c F ≠ 0 := by sorry
