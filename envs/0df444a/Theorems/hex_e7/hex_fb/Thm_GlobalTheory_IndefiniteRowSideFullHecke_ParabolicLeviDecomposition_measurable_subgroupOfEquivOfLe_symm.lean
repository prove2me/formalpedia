-- Prove2me | Theorems.hex_e7.hex_fb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ParabolicLeviDecomposition_measurable_subgroupOfEquivOfLe_symm
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition.measurable_subgroupOfEquivOfLe_symm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:15:58.446568+00:00
-- url     : https://prove2.me/theorems/e7fb8d10-a292-5484-8fe4-00ffdad3dda8
-- title:
--   Parabolic Levi Decomposition: measurable subgroup Of Equiv Of Le symm
-- statement:
--   The Parabolic Levi Decomposition construction uses the measurable subgroup Of Equiv Of Le symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ParabolicLeviDecomposition.lean#L153-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ParabolicLeviDecomposition.lean#L153-L154

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.SmGL GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.SplitWeil Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped NNReal
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition
variable (F : Type) [Field F] [NumberField F] (r : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F)))
variable {F r S} (P : ∀ v : S, ParabLevi (Fv F v.1) r)
variable {H : Type} [Group H] [MeasurableSpace H] {T M : Subgroup H}

theorem GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition.measurable_subgroupOfEquivOfLe_symm (h : T ≤ M) : Measurable (Subgroup.subgroupOfEquivOfLe h).symm := by sorry
