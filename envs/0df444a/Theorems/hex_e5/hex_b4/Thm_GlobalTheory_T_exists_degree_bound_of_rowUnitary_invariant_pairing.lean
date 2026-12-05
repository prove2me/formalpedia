-- Prove2me | Theorems.hex_e5.hex_b4.Thm_GlobalTheory_T_exists_degree_bound_of_rowUnitary_invariant_pairing
-- name    : GlobalTheory.T.exists_degree_bound_of_rowUnitary_invariant_pairing
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:29:42.954693+00:00
-- url     : https://prove2.me/theorems/e5b4456f-8307-5828-916f-9c6bb09e21ba
-- title:
--   T: exists degree bound of row Unitary invariant pairing
-- statement:
--   The T construction uses the exists degree bound of row Unitary invariant pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDegreeBoundOfRowUnitaryInvariantPairingStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDegreeBoundOfRowUnitaryInvariantPairingStatement.lean#L8-L9

import Mathlib
import Definitions.hex_2b.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDegreeBoundOfRowUnitaryInvariantPairing
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_33.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDegreeBoundOfRowUnitaryInvariantPairingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory GlobalTheory.DefLift GlobalTheory.Chain
open scoped ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_degree_bound_of_rowUnitary_invariant_pairing : ∀ (ι : Type) [Fintype ι] (m n : ℕ) (X : Type) [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] (π : ι → Matrix.unitaryGroup (Fin m) ℂ → Module.End ℂ X) (β : Pol ι m n →ₗ[ℂ] X →ₗ[ℂ] ℂ), (∀ τ u P x, β (rowSub n τ u P) (π τ u x) = β P x) → ∃ d : ℕ, ∀ α : ι × Fin m × Fin n →₀ ℕ, d < α.degree → β (MvPolynomial.monomial α 1) = 0 := by sorry
