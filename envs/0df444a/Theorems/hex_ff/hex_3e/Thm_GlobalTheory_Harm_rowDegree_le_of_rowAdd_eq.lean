-- Prove2me | Theorems.hex_ff.hex_3e.Thm_GlobalTheory_Harm_rowDegree_le_of_rowAdd_eq
-- name    : GlobalTheory.Harm.rowDegree_le_of_rowAdd_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:42:45.572272+00:00
-- url     : https://prove2.me/theorems/ff3eb6f0-04c3-4d66-80d3-0eca979a145f
-- title:
--   Harm: row Degree le of row Add eq
-- statement:
--   The Harm construction uses the row Degree le of row Add eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/CoordLetterEquivApplyConjugate.lean#L32-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/CoordLetterEquivApplyConjugate.lean#L32-L113

import Mathlib
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_77.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConjEmbRt
import Definitions.hex_4e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoordLetterEquivApplyConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GlobalTheory GlobalTheory.Harm
variable {T κ : Type*} [Fintype κ] {p q : ℕ}

theorem GlobalTheory.Harm.rowDegree_le_of_rowAdd_eq {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {t : T}
    {r r' : Fin p ⊕ Fin q} (hr : r ≠ r') {P : Poly R T p q κ} (hP : P ≠ 0) {d d' : ℕ}
    (hd : IsWeightedHomogeneous (rowInd t r) P d) (hd' : IsWeightedHomogeneous (rowInd t r') P d')
    (h : ∀ s : ℤ, rowAdd t r r' (s : R) P = P) : d' ≤ d := by sorry
