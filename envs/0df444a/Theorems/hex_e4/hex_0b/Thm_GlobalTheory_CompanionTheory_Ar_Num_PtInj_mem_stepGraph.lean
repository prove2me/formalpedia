-- Prove2me | Theorems.hex_e4.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_mem_stepGraph
-- name    : GlobalTheory.CompanionTheory.Ar.Num.PtInj.mem_stepGraph
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:59:55.896509+00:00
-- url     : https://prove2.me/theorems/e40bc868-c2e5-55b2-87e4-3521fe11d61b
-- title:
--   Pt Inj: mem step Graph
-- statement:
--   The Pt Inj construction uses the mem step Graph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ValMulLeOfCyclicKer.lean#L394-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ValMulLeOfCyclicKer.lean#L394-L416

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_23.hex_44.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderLatticeBaseStatement
import Definitions.hex_94.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasFinColengthOfHasLen
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_d8.hex_1a.Def_ReciprocityTheory_DualLattices_MemAugIdeal
import Definitions.hex_44.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValMulLeOfCyclicKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PtInj
variable {F : Type} [Field F] {n : ℕ}
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
variable {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData C F n Sg r s)

theorem GlobalTheory.CompanionTheory.Ar.Num.PtInj.mem_stepGraph (τ : Sg) (χ₁ : F → C) (i : Fin n) (t : C) (m : Fin (r τ) → C) :
    (t, m) ∈ D.stepGraph τ χ₁ i ↔ ∃ g, (g, m) ∈ D.Th τ ∧
      ∀ x ∈ flagSub (Pi.basisFun F (Fin n)) ((i : ℕ) + 1), g x = t * χ₁ (x i) := by sorry
