-- Prove2me | Theorems.hex_ef.hex_7c.Thm_GlobalTheory_RelabDR_fam_eq_single
-- name    : GlobalTheory.RelabDR.fam_eq_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:55:04.280784+00:00
-- url     : https://prove2.me/theorems/ef7c75f8-c19a-5d85-a237-a24547f0f63e
-- title:
--   Relab DR: fam eq single
-- statement:
--   The Relab DR construction uses the fam eq single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenFamilyRelabelledSigns.lean#L19-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenFamilyRelabelledSigns.lean#L19-L50

import Mathlib
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSub
import Definitions.hex_1d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFamilyRelabelledSigns
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RelabDR

theorem GlobalTheory.RelabDR.fam_eq_single : ∀ (D : D7) (O : Setup D), (∀ i, GlobalTheory.RelabDR.sg O i = 1 ∨ GlobalTheory.RelabDR.sg O i = -1) ∧ ∀ (R : ℝ) (i : GlobalTheory.EigWhole.Var O), (∃ z, GlobalTheory.RelabDR.ix O i = .inl z ∧ GlobalTheory.EigWhole.fam O ∅ R i = Finsupp.single (ArIn.ind ∅, some R, .inl (z.1, (z.2 : ℕ))) (GlobalTheory.RelabDR.sg O i)) ∨ ∃ z k, GlobalTheory.RelabDR.ix O i = .inr z ∧ (letters O.S.Dw)[k]? = some z ∧ GlobalTheory.EigWhole.fam O ∅ R i = Finsupp.single (ArIn.ind ∅, some R, .inr k) (GlobalTheory.RelabDR.sg O i) := by sorry
