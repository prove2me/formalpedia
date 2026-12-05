-- Prove2me | Theorems.hex_ea.hex_18.Thm_GlobalTheory_LowIrr_lowShape
-- name    : GlobalTheory.LowIrr.lowShape
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:25:02.301982+00:00
-- url     : https://prove2.me/theorems/ea181d7b-9a73-5980-b1b1-d206a75ea9f6
-- title:
--   Low Irr: low Shape
-- statement:
--   The Low Irr construction uses the low Shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFockAct1Diag.lean#L85-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFockAct1Diag.lean#L85-L108

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_ef.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFockAct1Diag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH
noncomputable section
open GlobalTheory GlobalTheory.LowIrr

theorem GlobalTheory.LowIrr.lowShape : ∀ (P Q R S : ℕ) (x : ℚ) (k k' : ℕ), x - Formalism.BasicNotions.TH.cPair R S = k →
    x + Formalism.BasicNotions.TH.cPair R S = k' → ∀ f ∈ GlobalTheory.KFixIrr.lowOne P Q R S x (P * k + Q * k'),
    (∀ l ∈ f.vars, Formalism.BasicNotions.TH.linePos l = true) ∧ f.IsHomogeneous (P * k + Q * k') := by sorry
