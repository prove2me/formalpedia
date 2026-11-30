-- Prove2me | Theorems.hex_ff.hex_5f.Thm_GlobalTheory_CompanionTheory_ZjContract_zjDiag_ratio
-- name    : GlobalTheory.CompanionTheory.ZjContract.zjDiag_ratio
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:34:44.781829+00:00
-- url     : https://prove2.me/theorems/ff5f571e-f943-5c80-8acc-a12d4100cc8b
-- title:
--   Zj Contract: zj Diag ratio
-- statement:
--   The Zj Contract construction uses the zj Diag ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractingCentralUnipotentCongruence.lean#L98-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractingCentralUnipotentCongruence.lean#L98-L108

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_ae.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractingCentralUnipotentCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZjContract
open GroundTheory.Automorphic GroundTheory.Automorphic.Parabolic GroundTheory.Automorphic.GLnLocal
open GroundTheory.Automorphic.Iwasawa ValuativeRel Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.ZjContract.zjDiag_ratio {h N : ℕ} (d : Fin h → ℕ) (hd : ∑ a, d a = N) {t : kˣ}
    (ht : valuation k (t : k) ≤ 1) (j : Fin h) {i l : Fin N}
    (hil : Zl.JC.blockIdx d hd i < Zl.JC.blockIdx d hd l) :
    valuation k ((zjDiag d hd t j i : k) * (((zjDiag d hd t j l)⁻¹ : kˣ) : k)) ≤ 1 := by sorry
