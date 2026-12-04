-- Prove2me | Theorems.hex_fa.hex_5d.Thm_GlobalTheory_CompanionTheory_LBoundProof_mul_le_sq_add_sq
-- name    : GlobalTheory.CompanionTheory.LBoundProof.mul_le_sq_add_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:17:51.871345+00:00
-- url     : https://prove2.me/theorems/fa5db79c-6021-5c88-a01e-1a32f810dabc
-- title:
--   LBound Proof: mul le sq add sq
-- statement:
--   The LBound Proof construction uses the mul le sq add sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulLeSqAddSq.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulLeSqAddSq.lean#L16-L23

import Mathlib
import Definitions.hex_de.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_SFunOf
import Definitions.hex_ab.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulLeSqAddSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1 PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E1
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LBoundProof
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem GlobalTheory.CompanionTheory.LBoundProof.mul_le_sq_add_sq (p q : ℝ≥0∞) : p * q ≤ p ^ 2 + q ^ 2 := by sorry
