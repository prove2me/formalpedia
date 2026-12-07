-- Prove2me | Theorems.hex_e2.hex_af.Thm_GlobalTheory_ColmezLift_exists_fix
-- name    : GlobalTheory.ColmezLift.exists_fix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:46:58.239729+00:00
-- url     : https://prove2.me/theorems/e2af3d41-f150-58ac-8c6f-351250eae1d9
-- title:
--   Colmez Lift: exists fix
-- statement:
--   The Colmez Lift construction uses the exists fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobeniusLiftLubinTate.lean#L26-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobeniusLiftLubinTate.lean#L26-L87

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_63.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusLiftLubinTate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.ColmezLift
variable {A : Type} [CommRing A]

theorem GlobalTheory.ColmezLift.exists_fix (p : A) [IsAdicComplete (Ideal.span {p}) A] (l : ℕ) [Fact l.Prime]
    (hl : (l : A) ∈ Ideal.span {p}) (f : ℕ) (hf : 1 ≤ f) (ψ : A ≃+* A) (hψp : ψ p = p)
    (hψ : ∀ a, p ∣ ψ a - a ^ l ^ f) (y0 : A) : ∃ ω, p ∣ ω - y0 ∧ ψ ω = p * ω + ω ^ l ^ f := by sorry
