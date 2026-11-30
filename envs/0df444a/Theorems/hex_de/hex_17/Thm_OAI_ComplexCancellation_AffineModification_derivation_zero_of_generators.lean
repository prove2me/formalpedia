-- Prove2me | Theorems.hex_de.hex_17.Thm_OAI_ComplexCancellation_AffineModification_derivation_zero_of_generators
-- name    : OAI.ComplexCancellation.AffineModification.derivation_zero_of_generators
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T20:11:36.989279+00:00
-- url     : https://prove2.me/theorems/de179fcc-2972-4eb6-ac0d-a9dbe232091e
-- title:
--   A derivation of $R[\tau,V]/(\tau^2V-v)$ vanishing on $R$, $\tau$ and $V$ is zero
-- statement:
--   Let $k$ be a field, $R$ a commutative $k$-algebra and $v \in R$. Let $T_v = R[X_0,X_1]/(X_0^2X_1 - v)$, and write $\tau$ and $V$ for the classes of $X_0$ and $X_1$, so that $\tau^2 V = v$. Regard $T_v$ as a $k$-algebra through $k \to R \to T_v$, and for $r \in R$ write $\bar r$ for its image in $T_v$. Let $D : T_v \to T_v$ be a $k$-linear derivation.
--
--   If $D$ annihilates all coefficients and both generators, then $D$ is identically zero:
--
--   $$
--   \Big(\forall\, r \in R:\ D(\bar r) = 0\Big)\ \wedge\ D(\tau) = 0\ \wedge\ D(V) = 0 \quad\Longrightarrow\quad D = 0 .
--   $$
--
--   This is the uniqueness principle for derivations of $T_v$, which is generated as an algebra by $\tau$ and $V$ over the image of $R$: two derivations of $T_v$ that agree on $R$, on $\tau$ and on $V$ coincide (apply the statement to their difference). It is used to recognise that a derivation vanishes, or equals another one, by checking it on these generators only.
--
--   **Formalization Note** Only the field structure of $k$ is used: the characteristic-zero hypothesis on $k$ and the domain hypothesis on $R$ that are in force in the surrounding Lean section are omitted, and there is no hypothesis on $v$. The map $r \mapsto \bar r$ is `coefficientHom v`, the structure map $R \to T_v$ as a $k$-algebra homomorphism.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Algebra/AffineCancellation/Extraction.lean#L78-L94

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

open OAI OAI.ComplexCancellation OAI.ComplexCancellation.AffineModification
open MvPolynomial
variable {k R : Type*} [Field k] [CharZero k] [CommRing R] [IsDomain R] [Algebra k R]
variable (v : R) (hv : v ≠ 0)

omit [CharZero k] [IsDomain R] in
theorem OAI.ComplexCancellation.AffineModification.derivation_zero_of_generators (D : Derivation k (T R v) (T R v))
    (hc : ∀ r, D (coefficientHom (k := k) v r)=0)
    (hτ : D (τ R v)=0) (hV : D (V R v)=0) : D=0 := by sorry
