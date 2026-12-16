-- Prove2me | Theorems.hex_fc.hex_6d.Thm_GlobalTheory_PolFan_Mark_Exist_cone_sum
-- name    : GlobalTheory.PolFan.Mark.Exist.cone_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:22:42.890073+00:00
-- url     : https://prove2.me/theorems/fc6d1d2b-42f0-5728-a195-95dc30961ba8
-- title:
--   Exist: cone sum
-- statement:
--   The Exist construction uses the cone sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolFanExistsMarkedFormInCell.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolFanExistsMarkedFormInCell.lean#L49-L55

import Mathlib
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_c5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierDimLeOfAddCellGenerators
import Definitions.hex_2b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeCellOfInFaceOfCellFormCMFieldStatement
import Definitions.hex_ad.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellLeastDimVanishesWhereFormVanishesDiagonalStatement
import Definitions.hex_f7.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvFunEvalZAddOfLinearOnRealCone
import Definitions.hex_66.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSummandsOfEvalZAdditiveCell
import Definitions.hex_bd.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteBilinFormAbsLe
import Definitions.hex_24.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BilinFormExistsPrimitiveOfNeZero
import Definitions.hex_9f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemClosureSumIndecomposableFaceOfAdditiveStatement
import Definitions.hex_04.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanExistsMarkedFormInCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.Mark
open GlobalTheory GlobalTheory.PolFan
open GlobalTheory.PolFan.Mark
open GlobalTheory.PolFan.Mark.Exist
variable {X : Type} [AddCommGroup X] {m : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X}

theorem GlobalTheory.PolFan.Mark.Exist.cone_sum {S : Finset (LinearMap.BilinForm ℤ X)} (h : ∀ x ∈ S, InRCone γ x) : InRCone γ (∑ x ∈ S, x) := by sorry
