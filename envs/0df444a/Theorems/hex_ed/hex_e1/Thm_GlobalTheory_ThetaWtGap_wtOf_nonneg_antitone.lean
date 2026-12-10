-- Prove2me | Theorems.hex_ed.hex_e1.Thm_GlobalTheory_ThetaWtGap_wtOf_nonneg_antitone
-- name    : GlobalTheory.ThetaWtGap.wtOf_nonneg_antitone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T09:34:25.512364+00:00
-- url     : https://prove2.me/theorems/ede17027-5491-5cfb-a94f-ba292b5b008e
-- title:
--   Theta Wt Gap: wt Of nonneg antitone
-- statement:
--   The Theta Wt Gap construction uses the wt Of nonneg antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaWeightExponentsOfLargeGap.lean#L12-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaWeightExponentsOfLargeGap.lean#L12-L46

import Mathlib
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_a7.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BarCompSubsetClosure
import Definitions.hex_82.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaWeightExponentsOfLargeGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.AllWt (Psi wtOf)
open GlobalTheory GlobalTheory.ThetaWtGap
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}

theorem GlobalTheory.ThetaWtGap.wtOf_nonneg_antitone (la : AllWt.Weight Dw) (m : ℤ) (ha : ∀ τ, Antitone (la τ))
    (hb : ∀ τ (k : Fin (Dw.p + Dw.q)), (k : ℕ) < Dw.p → m ≤ la τ k)
    (hs : ∀ τ (k : Fin (Dw.p + Dw.q)), Dw.p ≤ (k : ℕ) → la τ k ≤ -m) :
    (∀ x, 0 ≤ (wtOf Dw la m).1 x) ∧ ∀ τ, Antitone fun i => (wtOf Dw la m).1 (τ, i) := by sorry
