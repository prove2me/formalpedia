-- Prove2me | Theorems.hex_ed.hex_ad.Thm_GlobalTheory_NormSum_KernelAt_coprime_index
-- name    : GlobalTheory.NormSum.KernelAt.coprime_index
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:01:04.746153+00:00
-- url     : https://prove2.me/theorems/edadc750-27bc-5a94-b159-c3a2d764bf97
-- title:
--   Kernel At: coprime index
-- statement:
--   The Kernel At construction uses the coprime index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelAtPrimeEqSumTorsionTranslates.lean#L15-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelAtPrimeEqSumTorsionTranslates.lean#L15-L38

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTestVectorExpansionStatement
import Definitions.hex_a8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelAtPrimeEqSumTorsionTranslates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.KernelAt

theorem GlobalTheory.NormSum.KernelAt.coprime_index {V : Type*} [AddCommGroup V] (A₀ A₁ : AddSubgroup V) (hfg : A₁.FG) (s p : ℕ)
    (hp : p.Prime) (hs : Nat.Coprime s p) (h : ∀ x ∈ A₁, s • x ∈ A₀) :
    Nat.Coprime (A₀.addSubgroupOf A₁).index p := by sorry
