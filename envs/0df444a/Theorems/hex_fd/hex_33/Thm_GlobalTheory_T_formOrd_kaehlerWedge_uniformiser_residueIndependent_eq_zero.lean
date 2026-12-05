-- Prove2me | Theorems.hex_fd.hex_33.Thm_GlobalTheory_T_formOrd_kaehlerWedge_uniformiser_residueIndependent_eq_zero
-- name    : GlobalTheory.T.formOrd_kaehlerWedge_uniformiser_residueIndependent_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:23:22.835506+00:00
-- url     : https://prove2.me/theorems/fd334685-af96-51f9-bb52-4c95c60ed542
-- title:
--   T: form Ord kaehler Wedge uniformiser residue Independent eq zero
-- statement:
--   The T construction uses the form Ord kaehler Wedge uniformiser residue Independent eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormOrdKaehlerWedgeUniformiserResidueIndependentStatement.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormOrdKaehlerWedgeUniformiserResidueIndependentStatement.lean#L12-L17

import Mathlib
import Definitions.hex_bb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOrdKaehlerWedgeUniformiserResidueIndependent
import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_4a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOrdKaehlerWedgeUniformiserResidueIndependentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.formOrd_kaehlerWedge_uniformiser_residueIndependent_eq_zero : ∀ {K : Type} [Field K] (cK : ℂ →+* K) (F : Place cK) (m : ℕ) (π : K) (y : Fin m → K),
  F.ord π = 1 → (∀ i, y i ∈ F.ring) →
  (∀ P : MvPolynomial (Fin m) ℂ, P ≠ 0 → MvPolynomial.eval₂ cK y P ≠ 0 ∧ (MvPolynomial.eval₂ cK y P)⁻¹ ∈ F.ring) →
  TrBasis cK (Fin.cons π y : Fin (m + 1) → K) →
  F.formOrd (dForm cK (Fin.cons π y : Fin (m + 1) → K)) = 0 := by sorry
