-- Prove2me | Theorems.hex_dd.hex_06.Thm_SheetDecomposition_UnitZ_exists_section
-- name    : SheetDecomposition.UnitZ.exists_section
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:17:18.790238+00:00
-- url     : https://prove2.me/theorems/dd065901-44e5-5e2d-91b5-7c7f2bcbf3a5
-- title:
--   Unit Z: exists section
-- statement:
--   The Unit Z construction uses the exists section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushUnit.lean#L211-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushUnit.lean#L211-L240

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_c4.hex_a9.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
open SheetDecomposition.UnitZ
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ b, Fintype (ι b)]

theorem SheetDecomposition.UnitZ.exists_section (y : (Σ b, ι b) → Ω) (hy : ∀ b, ∃ i, y ⟨b, i⟩ ≠ 0) (htop : fnField k y = ⊤) (b : K → ℤ) (ρ : Ω) :
    ∃ (bf bg : K → ℕ) (f g : MRing ι k), IsMultiHomog f bf ∧ IsMultiHomog g bg ∧ aeval y g ≠ 0 ∧
      ρ * aeval y g = aeval y f ∧ (fun j => (bf j : ℤ) - bg j) = b := by sorry
