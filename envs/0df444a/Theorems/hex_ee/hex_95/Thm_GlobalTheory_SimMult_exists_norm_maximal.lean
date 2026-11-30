-- Prove2me | Theorems.hex_ee.hex_95.Thm_GlobalTheory_SimMult_exists_norm_maximal
-- name    : GlobalTheory.SimMult.exists_norm_maximal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T20:13:16.762086+00:00
-- url     : https://prove2.me/theorems/ee95100d-8c3d-41f3-a3eb-60d1244d9603
-- title:
--   Sim Mult: exists norm maximal
-- statement:
--   The Sim Mult construction uses the exists norm maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsSimTrivialOfMult.lean#L102-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsSimTrivialOfMult.lean#L102-L135

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_40.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimTrivialOfMult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SimMult
variable {O : Type*} [CommRing O] (σ : O →+* O)

theorem GlobalTheory.SimMult.exists_norm_maximal (hσ : ∀ x, σ (σ x) = x) (P : Ideal O) [hP : P.IsMaximal]
    [Finite (O ⧸ P)] (hne : ∃ t, σ t - t ∉ P) (ν : ℤ) (hν : (ν : O) ∉ P) :
    ∃ c, c * σ c - ν ∈ P := by sorry
