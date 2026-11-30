-- Prove2me | Theorems.hex_de.hex_c1.Thm_PositivityTheory_RgUd_Form_U_Atom_avgF_add
-- name    : PositivityTheory.RgUd.Form.U.Atom.avgF_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:51:01.587904+00:00
-- url     : https://prove2.me/theorems/dec124d0-45bb-58e8-a697-91ccdca730cd
-- title:
--   Atom: avg F add
-- statement:
--   The Atom construction uses the avg F add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/InvSmulEqOfSmulEq.lean#L88-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/InvSmulEqOfSmulEq.lean#L88-L92

import Definitions.hex_64.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_FinSumFinEquivSymmDite
import Definitions.hex_6a.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_ChartRestriction
import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Atom
open PositivityTheory.RgUd.Form
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
  (ψ : AddChar k Circle)

theorem PositivityTheory.RgUd.Form.U.Atom.avgF_add {ξ : Fin (m + 1) → k} {v : V} (a b : Fin (m + 1) → k) (hb : π (colEl k m N h b) v = v)
    (hb' : ψ (ξ ⬝ᵥ b) = 1) :
    (starRingEnd ℂ ((ψ (ξ ⬝ᵥ (a + b)) : Circle) : ℂ)) • π (colEl k m N h (a + b)) v =
      (starRingEnd ℂ ((ψ (ξ ⬝ᵥ a) : Circle) : ℂ)) • π (colEl k m N h a) v := by sorry
