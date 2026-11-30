-- Prove2me | Theorems.hex_e9.hex_15.Thm_GlobalTheory_LocGL_ProjLine_Stable_mem_of_ballFn
-- name    : GlobalTheory.LocGL.ProjLine.Stable.mem_of_ballFn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:52:47.121135+00:00
-- url     : https://prove2.me/theorems/e915c879-b3b5-5d2b-ab72-48b13dd7bf80
-- title:
--   Stable: mem of ball Fn
-- statement:
--   The Stable construction uses the mem of ball Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyEquivContraOfChar.lean#L118-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyEquivContraOfChar.lean#L118-L129

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_0a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqSumBallFn
import Definitions.hex_83.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BallFnSubMemOfRadial
import Definitions.hex_ca.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BallFnMemAndOneMemOfSubMem
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix Topology
open scoped OnePoint
open GlobalTheory GlobalTheory.LocGL
open GlobalTheory.LocGL.ProjLine
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LocGL.ProjLine.Stable.mem_of_ballFn {S : Submodule ℂ (OnePoint k → ℂ)} (hS : Stable S) (h1 : ballFn (0 : k) 1 ∈ S)
    (h2 : (fun _ => (1 : ℂ)) ∈ S) {F : OnePoint k → ℂ} {r R : k} (hr : r ≠ 0)
    (hF : ∀ x b : k, valuation k b ≤ valuation k r → F ((x + b : k) : OnePoint k) = F x)
    (hF' : ∀ x : k, valuation k R < valuation k x → F x = F ∞) : F ∈ S := by sorry
