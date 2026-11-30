-- Prove2me | Theorems.hex_dd.hex_53.Thm_GlobalTheory_EisM_LipOne_lipschitz_one
-- name    : GlobalTheory.EisM.LipOne.lipschitz_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:15:58.499916+00:00
-- url     : https://prove2.me/theorems/dd53d67b-f11b-5ac0-b81f-d930c3f48111
-- title:
--   Lip One: lipschitz one
-- statement:
--   The Lip One construction uses the lipschitz one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LipschitzWeightOnePeriodicMeanZero.lean#L71-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LipschitzWeightOnePeriodicMeanZero.lean#L71-L150

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_17.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSumIccInvResidueCotStatement
import Definitions.hex_3a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumPeriodicCotEqQExpansionFourierStatement
import Definitions.hex_dd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummablePeriodicMulInvSubInvFloorStatement
import Definitions.hex_53.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSumIccPeriodicMulInvFloorDivStatement
import Definitions.hex_f8.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LipschitzWeightOnePeriodicMeanZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.LipOne

theorem GlobalTheory.EisM.LipOne.lipschitz_one : ∀ (L : ℕ) (φ : ZMod L → ℂ) (z : ℂ), 0 < L → 0 < z.im → hat φ 0 = 0 → Tendsto (fun R : ℕ => ∑ d ∈ Finset.Icc (-(R : ℤ)) R, φ (d : ZMod L) * trm 1 0 (z + d)) atTop (𝓝 (-2 * π * Complex.I / L * ∑' m : ℕ, hat φ (m + 1 : ℕ) * cexp (2 * π * Complex.I * (m + 1 : ℕ) * z / L))) := by sorry
