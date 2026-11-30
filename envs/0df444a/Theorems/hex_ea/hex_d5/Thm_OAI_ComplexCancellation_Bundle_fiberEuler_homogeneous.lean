-- Prove2me | Theorems.hex_ea.hex_d5.Thm_OAI_ComplexCancellation_Bundle_fiberEuler_homogeneous
-- name    : OAI.ComplexCancellation.Bundle.fiberEuler_homogeneous
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T20:16:52.962465+00:00
-- url     : https://prove2.me/theorems/ead5e9fc-27d1-4fc6-b24d-8f72969c6c7b
-- title:
--   The fiber Euler derivation of the bundle ring preserves the $\mathbb{Z}$-grading
-- statement:
--   Let $S = \mathbb{C}[a,b,c,d,u]/(ac - bd - 1)$, let $v = a^3b - a^2u^3 - d^2 \in S$, and let $B = S[\tau,V]/(\tau^2V - v)$ (the bundle ring), with $S$ identified with its image in $B$. Grade $B$ by $\mathbb{Z}$ with $S$ in degree $0$, $\deg\tau = -1$ and $\deg V = 2$: the piece $B_i$ is the $S$-span of the monomials $\tau^mV^n$ with $2n - m = i$ (the image of the weighted homogeneous polynomials of weight $i$).
--
--   Let $\varepsilon$ be the Euler derivation of $S$, i.e. the $\mathbb{C}$-derivation with $\varepsilon(a) = a$, $\varepsilon(d) = d$, $\varepsilon(b) = -b$, $\varepsilon(c) = -c$ and $\varepsilon(u) = 0$; it satisfies $\varepsilon(v) = 2v$. The fiber Euler derivation $\hat\varepsilon$ of $B$ is the $\mathbb{C}$-derivation that agrees with $\varepsilon$ on $S$ and satisfies $\hat\varepsilon(\tau) = 0$ and $\hat\varepsilon(V) = 2V$ (it is well defined because it sends $\tau^2V - v$ to $2(\tau^2V - v)$).
--
--   Then $\hat\varepsilon$ preserves the grading: for every $i \in \mathbb{Z}$ and every $r \in B$,
--
--   $$
--   r \in B_i \ \Longrightarrow\ \hat\varepsilon(r) \in B_i .
--   $$
--
--   So $\hat\varepsilon$ is a homogeneous derivation of degree $0$. This makes the grading compatible with equivariance: if a derivation of $B$ commutes with $\hat\varepsilon$, then so does each of its homogeneous components. In the proof that the hypersurface ring $A = \mathbb{C}[p,s,u,F,J]/\big(x^2F - (1+2sx)J - p^2J^2 - pu\big)$ with $x = s^2 + u^3 + p^2F$ is not a polynomial ring in four variables, this is applied to the top homogeneous component of a lifted locally nilpotent derivation of $B$.
--
--   **Formalization Note** $B$ is `Bundle.B`, $B_i$ is `valuationPieces i` (the pieces `AffineModification.pieces` of the modification, viewed as $\mathbb{C}$-submodules), and $\hat\varepsilon$ is `fiberEuler`, i.e. `AffineModification.euler v Euler Euler_v`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Algebra/AffineCancellation/BundleGrading.lean#L16-L32

import Mathlib
import Definitions.hex_f5.hex_4a.Def_ComplexCancellation
import Definitions.hex_43.hex_17.Def_OAI_Algebra_AffineCancellation_CylinderShift
import Definitions.hex_ec.hex_06.Def_OAI_Algebra_AffineCancellation_CylinderMaps
import Definitions.hex_5d.hex_12.Def_OAI_Algebra_AffineCancellation_Cylinder
import Definitions.hex_85.hex_9c.Def_OAI_Algebra_AffineCancellation_Dimension
import Definitions.hex_c5.hex_65.Def_OAI_Algebra_AffineCancellation_FactorDerivation
import Definitions.hex_74.hex_20.Def_OAI_Algebra_AffineCancellation_Orbit
import Definitions.hex_89.hex_b1.Def_OAI_Algebra_AffineCancellation_Order
import Definitions.hex_1e.hex_f6.Def_OAI_Algebra_AffineCancellation_LaurentDerivation
import Definitions.hex_5d.hex_ab.Def_OAI_Algebra_AffineCancellation_Clearing
import Definitions.hex_d5.hex_a8.Def_OAI_Algebra_AffineCancellation_GradedLND
import Definitions.hex_cc.hex_dd.Def_OAI_Algebra_AffineCancellation_QuotientGrading
import Definitions.hex_d8.hex_18.Def_OAI_Algebra_AffineCancellation_QuotientDerivation
import Definitions.hex_fa.hex_9a.Def_OAI_Algebra_AffineCancellation_Determinant
import Definitions.hex_78.hex_38.Def_OAI_Algebra_AffineCancellation_DeterminantRigidity
import Definitions.hex_f9.hex_bf.Def_OAI_Algebra_AffineCancellation_Quadric
import Definitions.hex_27.hex_75.Def_OAI_Algebra_AffineCancellation_Degeneration
import Definitions.hex_a8.hex_35.Def_OAI_Algebra_AffineCancellation_Rees
import Definitions.hex_d1.hex_70.Def_OAI_Algebra_AffineCancellation_ReesReduction
import Definitions.hex_99.hex_24.Def_OAI_Algebra_AffineCancellation_ReesDerivation
import Definitions.hex_44.hex_05.Def_OAI_Algebra_AffineCancellation_DegenerationGrading
import Definitions.hex_d2.hex_00.Def_OAI_Algebra_AffineCancellation_ReesGrading
import Definitions.hex_a7.hex_64.Def_OAI_Algebra_AffineCancellation_PositiveInvariant
import Definitions.hex_60.hex_4a.Def_OAI_Algebra_AffineCancellation_RelativeClearing
import Definitions.hex_45.hex_80.Def_OAI_Algebra_AffineCancellation_FractionDerivation
import Definitions.hex_d9.hex_f7.Def_OAI_Algebra_AffineCancellation_DifferentialSlice
import Definitions.hex_43.hex_1b.Def_OAI_Algebra_AffineCancellation_RationalSlice
import Definitions.hex_39.hex_1c.Def_OAI_Algebra_AffineCancellation_PolynomialSlice
import Definitions.hex_af.hex_92.Def_OAI_Algebra_AffineCancellation_Modification
import Definitions.hex_52.hex_6b.Def_OAI_Algebra_AffineCancellation_Bundle
import Definitions.hex_b1.hex_bc.Def_OAI_Algebra_AffineCancellation_ModificationGrading
import Definitions.hex_c8.hex_08.Def_OAI_Algebra_AffineCancellation_PolynomialDerivation
import Definitions.hex_42.hex_10.Def_OAI_Algebra_AffineCancellation_Extraction
import Definitions.hex_85.hex_87.Def_OAI_Algebra_AffineCancellation_PositiveObstruction
import Definitions.hex_02.hex_f4.Def_OAI_Algebra_AffineCancellation_TorsorFrame
import Definitions.hex_4c.hex_a8.Def_OAI_Algebra_AffineCancellation_TorsorInverse
import Definitions.hex_4c.hex_7d.Def_OAI_Algebra_AffineCancellation_ReplicaLift
import Definitions.hex_8b.hex_08.Def_OAI_Algebra_AffineCancellation_LaurentEuler
import Definitions.hex_56.hex_5a.Def_OAI_Algebra_AffineCancellation_Intertwining

open OAI OAI.ComplexCancellation OAI.ComplexCancellation.Bundle
open Determinant

theorem OAI.ComplexCancellation.Bundle.fiberEuler_homogeneous (i : ℤ) (r : B) (hr : r ∈ valuationPieces i) :
    fiberEuler r ∈ valuationPieces i := by sorry
