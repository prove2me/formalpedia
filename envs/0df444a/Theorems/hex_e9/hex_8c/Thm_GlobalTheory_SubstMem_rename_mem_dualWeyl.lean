-- Prove2me | Theorems.hex_e9.hex_8c.Thm_GlobalTheory_SubstMem_rename_mem_dualWeyl
-- name    : GlobalTheory.SubstMem.rename_mem_dualWeyl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:29:50.228994+00:00
-- url     : https://prove2.me/theorems/e98c3dcc-ef5e-505a-8339-ab196af983db
-- title:
--   Subst Mem: rename mem dual Weyl
-- statement:
--   The Subst Mem construction uses the rename mem dual Weyl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RenameMemDualWeyl.lean#L20-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RenameMemDualWeyl.lean#L20-L84

import Mathlib
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_0a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RenameMemDualWeyl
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
open GlobalTheory GlobalTheory.SubstMem
open Formalism.GradedWeylDivisibility
variable {K : Type} [Field K]
open NumberField IsDedekindDomain MvPolynomial
open scoped Matrix
variable {K : Type} [Field K]

theorem GlobalTheory.SubstMem.rename_mem_dualWeyl {a b : ℕ} (hab : a ≤ b) (ν : Fin a → ℕ) (ν' : Fin b → ℕ)
    (h1 : ∀ i, ν' (Fin.castLE hab i) = ν i) (h2 : ∀ j : Fin b, a ≤ (j : ℕ) → ν' j = 0)
    (f : MvPolynomial (Fin a × Fin a) K) (hf : f ∈ _root_.Formalism.GradedWeylDivisibility.dualWeyl K a a ν) :
    rename (Prod.map (Fin.castLE hab) (Fin.castLE hab)) f ∈ _root_.Formalism.GradedWeylDivisibility.dualWeyl K b b ν' := by sorry
