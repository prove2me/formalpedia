-- Prove2me | Theorems.hex_e7.hex_ef.Thm_PositivityTheory_RgUd_Form_U_Atom_blkAt_glEmb
-- name    : PositivityTheory.RgUd.Form.U.Atom.blkAt_glEmb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:52:30.21313+00:00
-- url     : https://prove2.me/theorems/e7efe47a-b13b-596b-8c0b-48f99c213ea0
-- title:
--   Atom: blk At gl Emb
-- statement:
--   The Atom construction uses the blk At gl Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/FinSumFinEquivSymmDite.lean#L114-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/FinSumFinEquivSymmDite.lean#L114-L120

import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerKer
import Definitions.hex_64.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_FinSumFinEquivSymmDite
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

theorem PositivityTheory.RgUd.Form.U.Atom.blkAt_glEmb (m N : ℕ) (h : m + 2 ≤ N) (g : GL (Fin (m + 1)) k) :
    blkAt k (m + 2) N h (glEmb k (m + 1) g) = blkAt k (m + 1) N (by omega) g := by sorry
