-- Prove2me | Theorems.hex_e2.hex_a9.Thm_GlobalTheory_EvMul_ev_subst_nmul
-- name    : GlobalTheory.EvMul.ev_subst_nmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:35:00.531293+00:00
-- url     : https://prove2.me/theorems/e2a99185-0f93-5f24-b60d-90fc5ad99618
-- title:
--   Ev Mul: ev subst nmul
-- statement:
--   The Ev Mul construction uses the ev subst nmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSubstEqZeroOfDegree.lean#L155-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSubstEqZeroOfDegree.lean#L155-L160

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_17.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousMvPowerSeriesAlgHomExtStatement
import Definitions.hex_cd.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstEqZeroOfDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries TensorProduct GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup WithConv
open GlobalTheory GlobalTheory.EvMul
variable {p : ℕ} {O : Type} [CommRing O]
variable [IsAdicComplete (Ideal.span {(p : O)}) O] {G : PDivGroup p O} {d : ℕ} (c : QLog.Chart G d)

theorem GlobalTheory.EvMul.ev_subst_nmul : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O]
    [IsAdicComplete (Ideal.span {(p : O)}) O] (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d)
    (n k : ℕ) (h : MvPowerSeries (Fin d) O),
    c.ev n (subst (nmul c.μ k) h) = PDiv.mulBy O (G.A n) k (c.ev n h) := by sorry
