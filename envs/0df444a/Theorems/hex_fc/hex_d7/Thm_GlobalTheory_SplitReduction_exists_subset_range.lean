-- Prove2me | Theorems.hex_fc.hex_d7.Thm_GlobalTheory_SplitReduction_exists_subset_range
-- name    : GlobalTheory.SplitReduction.exists_subset_range
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:08:19.447046+00:00
-- url     : https://prove2.me/theorems/fcd70377-7b89-5c98-a7e6-e59952f7b3d2
-- title:
--   Split Reduction: exists subset range
-- statement:
--   The Split Reduction construction uses the exists subset range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSemiAbelianModelSplitSpecialFibre.lean#L35-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSemiAbelianModelSplitSpecialFibre.lean#L35-L49

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_9e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtIsGtOfTorusExtension
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_9f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteTorusExtensionOfModel
import Definitions.hex_a7.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSemiAbelianModelSplitSpecialFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SplitReduction
open IsLocalRing
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.SplitReduction.exists_subset_range (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
    (s : Set (GlobalTheory.ZJ.kb p)) (hs : s.Finite) :
    ∃ (K' : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : K ≤ K') (_ : FiniteDimensional ℚ_[p] K'),
      s ⊆ Set.range (residueEmb K') := by sorry
