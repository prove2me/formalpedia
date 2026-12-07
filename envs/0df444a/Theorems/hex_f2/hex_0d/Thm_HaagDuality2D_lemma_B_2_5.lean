-- Prove2me | Theorems.hex_f2.hex_0d.Thm_HaagDuality2D_lemma_B_2_5
-- name    : HaagDuality2D.lemma_B_2_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:00.704066+00:00
-- url     : https://prove2.me/theorems/f20d2304-5a4a-52ba-b550-cebdf342ce4c
-- title:
--   Lemma B.2.5 — properties of $\hat\jmath=\langle\varepsilon_{(2)},\imath\rangle\varepsilon_{(1)}$
-- statement:
--   Let $A$ be a C\*-weak Hopf algebra, $\imath\in A$ the index element of Lemma B.2.3, and write $\varepsilon_{(1)}\otimes\varepsilon_{(2)}$ for the coproduct in $A^*$ of its unit $\varepsilon$. The element
--   $$\hat\jmath:=\langle\varepsilon_{(2)},\imath\rangle\,\varepsilon_{(1)}\in A^*$$
--   is hypercentral in $A^*$ and satisfies
--   1. $\hat\jmath=\langle\varepsilon_{(1)},\imath\rangle\varepsilon_{(2)}$;
--   2. $\imath=\langle\hat\jmath,1_{(1)}\rangle1_{(2)}=\langle\hat\jmath,1_{(2)}\rangle1_{(1)}$;
--   3. $\hat\jmath$ is positive, invariant under the antipode of $A^*$, and invertible, with
--   $$\hat\jmath^{-1}=\langle\varepsilon_{(2)},\imath^{-1}\rangle\varepsilon_{(1)}=\langle\varepsilon_{(1)},\imath^{-1}\rangle\varepsilon_{(2)}.$$
--
--   Its dual analogue $\jmath\in A$ enters the weights $\xi_L,\xi_R$ of the pulling-through identities.
--
--   Differences from the source:
--   - encoding: the dual C*-weak Hopf algebra $A^*$ of Remark 3.1.4 and the 'dual analogues' of elements of $A$ → a C*-algebra $B$ with a non-degenerate pairing $B\times A\to\mathbb C$ satisfying the formulas of Remark 3.1.4 (`CWHAPair`); a dual analogue is the same construction applied to the swapped pair; reason: gives positivity and functional calculus on $A^*$; $A^*$ with its C*-norm is such a $B$, and the constructions do not depend on the identification
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 66, Lemma B.2.5

import Mathlib
import Definitions.hex_e6.hex_e8.Def_HaagDuality2D_WeakHopf
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal
import Definitions.hex_3e.hex_07.Def_HaagDuality2D_TensorNetwork

open scoped TensorProduct ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open Filter

namespace HaagDuality2D

/-- Lemma B.2.5. Here `ε₍₁₎ ⊗ ε₍₂₎ = Δ_{A*}(1_{A*})` and `1₍₁₎ ⊗ 1₍₂₎ = Δ(1)`. -/
theorem lemma_B_2_5 {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (P : CWHAPair A B) :
    P.jhat ∈ P.hB.Hyp ∧
    P.jhat = slotL (P.pair.flip P.iota) (P.hB.comul 1) ∧
    P.iota = slotL (P.pair P.jhat) (P.hA.comul 1) ∧
    P.iota = slotR (P.pair P.jhat) (P.hA.comul 1) ∧
    0 ≤ P.jhat ∧ P.hB.antipode P.jhat = P.jhat ∧ IsUnit P.jhat ∧
    Ring.inverse P.jhat = slotR (P.pair.flip (Ring.inverse P.iota)) (P.hB.comul 1) ∧
    Ring.inverse P.jhat = slotL (P.pair.flip (Ring.inverse P.iota)) (P.hB.comul 1) := by sorry

end HaagDuality2D
