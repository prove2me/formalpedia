-- Prove2me | Theorems.hex_e1.hex_7a.Thm_GlobalTheory_InertParity_LengthSign_agree
-- name    : GlobalTheory.InertParity.LengthSign.agree
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:29:12.719054+00:00
-- url     : https://prove2.me/theorems/e17aa7b1-9b0e-5b6a-bfc1-7dbe4fe5386c
-- title:
--   Length Sign: agree
-- statement:
--   The Length Sign construction uses the agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RelIndexNeZeroOfMoves.lean#L106-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RelIndexNeZeroOfMoves.lean#L106-L119

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdxEqRelIndex
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrameEmbeddingUniqueFixedStatement
import Definitions.hex_6b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteQuotientComap
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RelIndexNeZeroOfMoves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.RatEqui GlobalTheory.InertParity
open scoped BigOperators Pointwise
noncomputable section
open GlobalTheory GlobalTheory.InertParity GlobalTheory.InertParity.LengthSign

theorem GlobalTheory.InertParity.LengthSign.agree (D : D7) {n : ℕ} (q : ℕ) (g k : GA D n) (h : TrivAt D q (k : GL (Fin n) (AE D))) :
    ∃ s : ℕ, Nat.Coprime s q ∧
      (∀ x ∈ AdLattice.lat (g : GL (Fin n) (AE D)), s • x ∈ AdLattice.lat ((g * k : GA D n) : GL (Fin n) (AE D))) ∧
      ∀ x ∈ AdLattice.lat ((g * k : GA D n) : GL (Fin n) (AE D)), s • x ∈ AdLattice.lat (g : GL (Fin n) (AE D)) := by sorry
