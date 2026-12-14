-- Prove2me | Theorems.hex_e5.hex_a4.Thm_ChainMapHierarchy_theorem_B_3
-- name    : ChainMapHierarchy.theorem_B_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:37:26.281357+00:00
-- url     : https://prove2.me/theorems/e5a47de9-5a1e-55c3-8942-666996863889
-- title:
--   Theorem B.3 — $[C,D]_\bullet\simeq(D\otimes C^\vee)_\bullet$ over any commutative ring
-- statement:
--   For every commutative ring $R$ and all based chain complexes $C,D$ over $R$ (Definition B.1: finitely many nonzero components, each free with a finite basis), there is an isomorphism of chain complexes $[C,D]_\bullet\simeq(D\otimes C^\vee)_\bullet$ (Eq. (B13)). Here $[C,D]$ carries the signs of Definition B.2, $C^\vee=[C,R_0]$ (Eqs. (B10)-(B12)), and the tensor product carries the Koszul sign of Eq. (B16a).
--
--   Differences from the source:
--   - encoding: a based chain complex ($\partial_j\partial_{j+1}=0$, $\partial$ lowers the degree by one) → the data `BasedComplex` together with the hypothesis `IsChainComplex`; reason: the complex axioms are a separate predicate so that constructions (tensor products, internal homs) are plain data; the instances are the same
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Theorem B.3, p. 62

import Mathlib
import Definitions.hex_89.hex_c2.Def_ChainMapHierarchy_RingComplexes

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Theorem B.3**, arXiv:2609.02999v1, p. 62.

For any commutative ring `R` and any based chain complexes `C`, `D` over `R` (bounded, free, with
finite bases: Definition B.1), there is an isomorphism of chain complexes
`[C, D]_• ≃ (D ⊗ C^∨)_•` (Eq. (B13)), with the signs of Definition B.2 (Eq. (B6)), the dual
`C^∨ = [C, R_0]` (Eqs. (B10)-(B12)) and the Koszul sign of the tensor product (Eq. (B16a)). -/
theorem theorem_B_3 {R : Type} [CommRing R] (C D : BasedComplex R) (hC : C.IsChainComplex)
    (hD : D.IsChainComplex) :
    Nonempty (ChainIso (ihomR C D) (tensorR D (dualR C))) := by sorry

end ChainMapHierarchy
