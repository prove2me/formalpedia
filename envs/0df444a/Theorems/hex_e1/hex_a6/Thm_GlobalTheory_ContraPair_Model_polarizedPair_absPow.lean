-- Prove2me | Theorems.hex_e1.hex_a6.Thm_GlobalTheory_ContraPair_Model_polarizedPair_absPow
-- name    : GlobalTheory.ContraPair.Model.polarizedPair_absPow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:44:28.716986+00:00
-- url     : https://prove2.me/theorems/e1a60084-5b33-52a5-b1c6-2149d6447e76
-- title:
--   Model: polarized Pair abs Pow
-- statement:
--   The Model construction uses the polarized Pair abs Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PolarizedPairLineIff.lean#L181-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PolarizedPairLineIff.lean#L181-L189

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedPairLineIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GalOfCusp
open GlobalTheory GlobalTheory.ContraPair GlobalTheory.ContraPair.Model
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}

theorem GlobalTheory.ContraPair.Model.polarizedPair_absPow (s : ℝ) : ∃ χ, PolarizedPair (line le_rfl (GlobalTheory.HeckeGal.Model.absPow L s)) χ := by sorry
