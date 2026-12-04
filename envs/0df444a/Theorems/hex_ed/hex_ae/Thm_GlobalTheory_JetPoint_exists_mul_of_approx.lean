-- Prove2me | Theorems.hex_ed.hex_ae.Thm_GlobalTheory_JetPoint_exists_mul_of_approx
-- name    : GlobalTheory.JetPoint.exists_mul_of_approx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:10:45.436838+00:00
-- url     : https://prove2.me/theorems/edae84d9-82d4-5b60-b38f-101ebb9b871a
-- title:
--   Jet Point: exists mul of approx
-- statement:
--   The Jet Point construction uses the exists mul of approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsMulOfApprox.lean#L283-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsMulOfApprox.lean#L283-L311

import Mathlib
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_0a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RenameMemDualWeyl
import Definitions.hex_46.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubDSharpInDeg
import Definitions.hex_7a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDenOfValLeOne
import Definitions.hex_7e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValDetLe
import Definitions.hex_7c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemExtLatOfMemLocP
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.JetPoint
open Formalism.GradedWeylDivisibility (blockAct)
variable {K L Γ : Type} [Field K] [NumberField K] [Field L] [LinearOrderedCommGroupWithZero Γ]

theorem GlobalTheory.JetPoint.exists_mul_of_approx (w : HeightOneSpectrum (𝓞 K)) (v : Valuation L Γ) (σ : K →+* L)
    (hσ : ∀ x : K, v (σ x) ≤ 1 ↔ w.valuation K x ≤ 1) (x c : K)
    (h : ∀ ε : K, ε ≠ 0 → ∃ z : L, v z ≤ 1 ∧ v (σ x - σ c * z) ≤ v (σ ε)) :
    ∃ u : K, w.valuation K u ≤ 1 ∧ x = c * u := by sorry
