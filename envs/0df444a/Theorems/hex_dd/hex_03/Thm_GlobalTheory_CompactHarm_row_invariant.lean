-- Prove2me | Theorems.hex_dd.hex_03.Thm_GlobalTheory_CompactHarm_row_invariant
-- name    : GlobalTheory.CompactHarm.row_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:40:51.444543+00:00
-- url     : https://prove2.me/theorems/dd037bf4-ca97-4688-b508-b2bb03590391
-- title:
--   Compact Harm: row invariant
-- statement:
--   The Compact Harm construction uses the row invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L43-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L43-L50

import Mathlib
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
open GlobalTheory GlobalTheory.CompactHarm
variable {σ τ : Type} {k l m p q : ℕ}

theorem GlobalTheory.CompactHarm.row_invariant [DecidableEq σ] (z : Fin k × Fin m → σ) (hz : Function.Injective z)
    (P : MvPolynomial σ ℂ) {a b : Fin k} (hab : a < b) :
    rowOp ℂ z a b P = 0 ↔ ∀ t : ℂ,
      bind₁ (fun s => X s + ∑ i, if s = z (b, i) then C t * X (z (a, i)) else 0) P = P := by sorry
