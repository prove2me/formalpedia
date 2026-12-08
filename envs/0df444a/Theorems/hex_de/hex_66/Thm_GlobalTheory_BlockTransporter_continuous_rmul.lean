-- Prove2me | Theorems.hex_de.hex_66.Thm_GlobalTheory_BlockTransporter_continuous_rmul
-- name    : GlobalTheory.BlockTransporter.continuous_rmul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T00:50:32.887692+00:00
-- url     : https://prove2.me/theorems/de664be7-32bf-50ad-91a2-73fa2366d385
-- title:
--   Block Transporter: continuous rmul
-- statement:
--   The Block Transporter construction uses the continuous rmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FrameActionUpperTriangularBlockExists.lean#L83-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FrameActionUpperTriangularBlockExists.lean#L83-L87

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_e5.hex_50.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_ProperlyDiscontinuousFlags
import Definitions.hex_97.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FiniteOfLocallyFinite
import Definitions.hex_2a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_PropDiscOfFlagDomainData
import Definitions.hex_52.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtOfFrameEqOfPointEq
import Definitions.hex_61.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryMulUpperTriangular
import Definitions.hex_bd.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameActionUpperTriangularBlockExists
import Theorems.hex_1d.hex_76.Thm_GlobalTheory_Unfold_continuous_rmul
import Theorems.hex_b9.hex_5c.Thm_GlobalTheory_UnitaryInvMeasure_continuous_rmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.BlockTransporter
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.BlockTransporter.continuous_rmul (X : Data E r) : Continuous fun p : Frame X.Ψ r × Frame X.Ψ r => rmul p.1 p.2 := by sorry
