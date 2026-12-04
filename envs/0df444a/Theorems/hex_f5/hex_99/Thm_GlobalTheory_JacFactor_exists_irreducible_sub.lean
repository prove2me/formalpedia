-- Prove2me | Theorems.hex_f5.hex_99.Thm_GlobalTheory_JacFactor_exists_irreducible_sub
-- name    : GlobalTheory.JacFactor.exists_irreducible_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:58:23.838855+00:00
-- url     : https://prove2.me/theorems/f599973d-da07-5219-a99b-f43dedd20746
-- title:
--   Jac Factor: exists irreducible sub
-- statement:
--   The Jac Factor construction uses the exists irreducible sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCuspidalOfIsSubquotient.lean#L49-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCuspidalOfIsSubquotient.lean#L49-L113

import Mathlib
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalOfIsCuspidal
import Definitions.hex_d9.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetNontrivial
import Definitions.hex_39.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleQuotientFinitelyGeneratedRepStatement
import Definitions.hex_9d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedJacquetTwoBlocksFinitelyGeneratedStatement
import Definitions.hex_e7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCuspidalJacquetModuleSecondBlockOfVanishingStatement
import Definitions.hex_aa.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmoothDualNeZeroAtVectorStatement
import Definitions.hex_08.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitarisableComplexRepOfSupercuspidalUnitaryCeStatement
import Definitions.hex_90.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNonzeroIntertwiningMapFromUnitarySupercuspStatement
import Definitions.hex_b7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveTensorLiftEquivariantMapsOfIrreducibleStatement
import Definitions.hex_13.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivExteriorTensorOfIrreducibleProdRepStatement
import Definitions.hex_d6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCuspidalOfIsSubquotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Topology
open GlobalTheory GlobalTheory.JacFactor
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.JacFactor.exists_irreducible_sub {b : ℕ} (hb : 0 < b) {X : Type} [AddCommGroup X] [Module ℂ X] [Nontrivial X]
    (τ : Representation ℂ (GL (Fin b) k) X) (hτ : IsCuspidal τ)
    (hz : ∀ z ∈ Subgroup.center (GL (Fin b) k), ∃ c : ℂ, ∀ w, τ z w = c • w) :
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (ρ : Representation ℂ (GL (Fin b) k) Y),
      ρ.IsIrreducible ∧ IsCuspidal ρ ∧ ∃ ι : Y →ₗ[ℂ] X, ι ≠ 0 ∧ ∀ g v, ι (ρ g v) = τ g (ι v) := by sorry
