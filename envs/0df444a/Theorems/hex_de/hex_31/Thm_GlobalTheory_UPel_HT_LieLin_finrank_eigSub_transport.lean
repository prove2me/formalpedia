-- Prove2me | Theorems.hex_de.hex_31.Thm_GlobalTheory_UPel_HT_LieLin_finrank_eigSub_transport
-- name    : GlobalTheory.UPel.HT.LieLin.finrank_eigSub_transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:10:13.265567+00:00
-- url     : https://prove2.me/theorems/de3185be-dd25-5242-8a8e-267a873c2e1d
-- title:
--   Lie Lin: finrank eig Sub transport
-- statement:
--   The Lie Lin construction uses the finrank eig Sub transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KottwitzLieConditionLocallyCutOutByIdeal.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KottwitzLieConditionLocallyCutOutByIdeal.lean#L33-L36

import Mathlib
import Definitions.hex_9e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatActApply
import Definitions.hex_5f.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeA
import Definitions.hex_f9.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineNbhdLieMatrixSmoothCommGroupStatement
import Definitions.hex_9f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionAtIffKottwitzModuleCondiStatement
import Definitions.hex_2f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieMultIffFinrankSimultaneousEigenSubmoduleStatement
import Definitions.hex_8a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzLieConditionModuleIffIdealLeKerStatement
import Definitions.hex_81.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealGeometricRankIffOfLieConditionStatement
import Definitions.hex_d7.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzLieConditionLocallyCutOutByIdeal
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin
variable {O T V W : Type} [CommRing O] [CommRing T] [AddCommGroup V] [Module T V] [AddCommGroup W] [Module T W]
  (ψ : O →+* Module.End T V) (ν : O →+* Module.End T W) (e : V ≃ₗ[T] W) (he : ∀ c v, e (ψ c v) = ν c (e v))
include he

theorem GlobalTheory.UPel.HT.LieLin.finrank_eigSub_transport (τ : O →+* T) :
    Module.finrank T (eigSub ψ τ) = Module.finrank T (eigSub ν τ) := by sorry
