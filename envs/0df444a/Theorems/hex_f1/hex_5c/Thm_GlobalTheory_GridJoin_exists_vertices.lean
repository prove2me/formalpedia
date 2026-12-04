-- Prove2me | Theorems.hex_f1.hex_5c.Thm_GlobalTheory_GridJoin_exists_vertices
-- name    : GlobalTheory.GridJoin.exists_vertices
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:08:36.358571+00:00
-- url     : https://prove2.me/theorems/f15c7b74-73d8-5456-a5ee-87e82f66fd05
-- title:
--   Grid Join: exists vertices
-- statement:
--   The Grid Join construction uses the exists vertices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOrthogonalSumLatticeSameLatticedSpace.lean#L121-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOrthogonalSumLatticeSameLatticedSpace.lean#L121-L166

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReLatSelf
import Definitions.hex_fc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOrthogonalSumLatticeSameLatticedSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridJoin
open GlobalTheory.ChiGrid GlobalTheory.VolRatioCompare
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts}

theorem GlobalTheory.GridJoin.exists_vertices (G : GridData L sc) : ∃ sp : Vertices L (G.pl.stA sc) (G.pl.stAbar sc),
    (∀ X, SameL (G.node X) ((⟨G.pl, G.ch, sp⟩ : GridData L sc).node X)) ∧
    ∀ X : Node, X.InRange D.R.m → (∀ j, X ≠ .grid 0 j) →
      (((⟨G.pl, G.ch, sp⟩ : GridData L sc).Λ X : Set _) = L0c D ((⟨G.pl, G.ch, sp⟩ : GridData L sc).V X)) := by sorry
