-- Prove2me | Theorems.hex_fe.hex_50.Thm_Formalism_MainNotions_G_ColumnFamilies_dualLattice_comp_integralMonoid_mem
-- name    : Formalism.MainNotions.G.ColumnFamilies.dualLattice_comp_integralMonoid_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:33:54.023043+00:00
-- url     : https://prove2.me/theorems/fe50ffa4-0cb5-5224-9bc4-6a6eec5530c9
-- title:
--   Column Families: dual Lattice comp integral Monoid mem
-- statement:
--   The Column Families construction uses the dual Lattice comp integral Monoid mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DualWeightVectorApplyEqZeroOfNeNeg.lean#L201-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DualWeightVectorApplyEqZeroOfNeNeg.lean#L201-L239

import Definitions.hex_c0.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ContragredientIrreducibleGeneratedByHighestWeigh
import Definitions.hex_de.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]

theorem Formalism.MainNotions.G.ColumnFamilies.dualLattice_comp_integralMonoid_mem [CharZero (KK O)] (E : GLOps n (KK O) V)
    (hE' : (⨆ mu : Fin n → ℤ, weightSp (dualOps E) mu) = ⊤)
    (M' : Submodule O (Module.Dual (KK O) V)) (hM' : UZStable (O := O) (dualOps E) M')
    {u : Module.End (KK O) V} (hu : u ∈ UZmon E) : ∀ ψ ∈ M', ψ ∘ₗ u ∈ M' := by sorry
