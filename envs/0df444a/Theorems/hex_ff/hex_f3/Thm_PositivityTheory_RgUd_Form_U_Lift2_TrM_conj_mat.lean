-- Prove2me | Theorems.hex_ff.hex_f3.Thm_PositivityTheory_RgUd_Form_U_Lift2_TrM_conj_mat
-- name    : PositivityTheory.RgUd.Form.U.Lift2.TrM.conj_mat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:48:12.043873+00:00
-- url     : https://prove2.me/theorems/fff3913e-336c-53fe-96e3-dbd871ba77af
-- title:
--   Tr M: conj mat
-- statement:
--   The Tr M construction uses the conj mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/FinSumFinEquivSymmEq.lean#L176-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/FinSumFinEquivSymmEq.lean#L176-L232

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_6a.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_FinSumFinEquivSymmEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir PositivityTheory.RgUd.Form
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2 PositivityTheory.RgUd.Form.U.Lift2.TrM
variable {k : Type} [Field k]

theorem PositivityTheory.RgUd.Form.U.Lift2.TrM.conj_mat (N a : ℕ) (B C U : Matrix (Fin N) (Fin N) k) (hBC : B * C = 1)
    (hB : ∀ r l : Fin N, (a ≤ (r : ℕ) ∨ a ≤ (l : ℕ)) → B r l = if r = l then 1 else 0)
    (hC : ∀ r l : Fin N, (a ≤ (r : ℕ) ∨ a ≤ (l : ℕ)) → C r l = if r = l then 1 else 0)
    (h1 : ∀ i j : Fin N, j < i → U i j = 0) (h2 : ∀ i, U i i = 1)
    (h3 : ∀ i j : Fin N, (j : ℕ) < a + 1 → U i j = if i = j then 1 else 0) :
    (∀ i j : Fin N, j < i → (B * U * C) i j = 0) ∧ (∀ i, (B * U * C) i i = 1) ∧
      (∀ i j : Fin N, (j : ℕ) < a + 1 → (B * U * C) i j = if i = j then 1 else 0) ∧
      (∀ i j : Fin N, a ≤ (i : ℕ) → (B * U * C) i j = U i j) := by sorry
