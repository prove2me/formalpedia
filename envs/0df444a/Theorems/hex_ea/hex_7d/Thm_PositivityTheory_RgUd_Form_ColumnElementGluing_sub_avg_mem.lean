-- Prove2me | Theorems.hex_ea.hex_7d.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_sub_avg_mem
-- name    : PositivityTheory.RgUd.Form.ColumnElementGluing.sub_avg_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:34:24.777021+00:00
-- url     : https://prove2.me/theorems/ea7d2827-08f4-5ee8-8013-abeb247ec351
-- title:
--   Column Element Gluing: sub avg mem
-- statement:
--   The Column Element Gluing construction uses the sub avg mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/SumTranslateTransversal.lean#L137-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/TransversalSums/SumTranslateTransversal.lean#L137-L160

import Definitions.hex_20.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_TransversalSums_ContinuousBlkAtApply
import Mathlib
import Definitions.hex_c9.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixIntegralOfAddCharTraceDual
import Definitions.hex_5c.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_TransversalSums_SumTranslateTransversal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir MeasureTheory
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing
open PositivityTheory.RgUd.Form
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (ψ : AddChar k Circle) {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GL (Fin N) k) V)

theorem PositivityTheory.RgUd.Form.ColumnElementGluing.sub_avg_mem (hψ : Continuous ψ) (hπ : IsSmooth π) (A : AddSubgroup (Fin (m + 1) → k)) (hA : IsLat A) (v : V) :
    v - avg ψ h π (xi0 k m) A v ∈ twKer π (derUnip k N (m + 1)) (lvlChar k ψ N (m + 1)) := by sorry
