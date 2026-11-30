-- Prove2me | Theorems.hex_dc.hex_41.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_hyp_example_4e61cbeb630d
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_hyp_example_4e61cbeb630d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:21:21.905455+00:00
-- url     : https://prove2.me/theorems/dc41566b-07be-53e6-855a-60adc5273c09
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume hyp example 4e61cbeb630d: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume hyp exam
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume hyp example 4e61cbeb630d construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume hyp example 4e61cbeb630d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsClosedUnitaryOfComplex.lean#L565-L580
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsClosedUnitaryOfComplex.lean#L565-L580

import Mathlib
import Definitions.hex_0a.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_SAOpenStatement
import Definitions.hex_ef.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsClosedUnitaryOfComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
open NumberField Matrix MeasureTheory
open scoped ENNReal ComplexOrder TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_hyp_example_4e61cbeb630d :
    IsDIntegral (hypPlane E)
      ((stdLattice E 2).toAddSubgroup.relIndex (dual (hypPlane E) (stdLattice E 2)).toAddSubgroup)
      (stdLattice E 2) ∧
    e₀ E ∈ stdLattice E 2 ∧ e₀ E ≠ 0 ∧ (hypPlane E).h (e₀ E) (e₀ E) = 0 ∧
    orbitSet (hypPlane E) (stdLattice E 2) (e₀ E) ⊆ stdLattice E 2 ∧
    (∀ u ∈ orbitSet (hypPlane E) (stdLattice E 2) (e₀ E), u ≠ 0 ∧ (hypPlane E).h u u = 0) ∧
    (∀ g : unitaryGroup (hypPlane E), g ∈ stab (hypPlane E) (stdLattice E 2) →
      ∀ u ∈ orbitSet (hypPlane E) (stdLattice E 2) (e₀ E),
        ((g : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) *ᵥ u ∈
          orbitSet (hypPlane E) (stdLattice E 2) (e₀ E)) ∧
    (∃ C : ℕ, ∀ u ∈ orbitSet (hypPlane E) (stdLattice E 2) (e₀ E),
      lineIndex (stdLattice E 2) u ≤ C) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«FiniteCovolume».«hyp_example» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_hyp_example_4e61cbeb630d
