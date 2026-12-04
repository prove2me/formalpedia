-- Prove2me | Theorems.hex_eb.hex_10.Thm_GlobalTheory_HodgeTateGlobal_chDiv_eq_chern
-- name    : GlobalTheory.HodgeTateGlobal.chDiv_eq_chern
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:05:55.454261+00:00
-- url     : https://prove2.me/theorems/eb10d01b-7311-5ce4-b215-93f5638ee5f8
-- title:
--   Hodge Tate Global: ch Div eq chern
-- statement:
--   The Hodge Tate Global construction uses the ch Div eq chern property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousAevalOfWeighted.lean#L237-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousAevalOfWeighted.lean#L237-L249

import Mathlib
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_2f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbCompEq
import Definitions.hex_23.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowerEmbeddingStatement
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAevalOfWeighted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer
open Formalism.BasicNotions.DivX (md)
open GlobalTheory GlobalTheory.HodgeTateGlobal
variable {D : D7} {XD : DivX D} (T : Loc D XD) {S : letI := D.host.cmStar; HSpace D.host.E} {κ : XD.Lev}
  (hS : HidaSetting D XD S κ) {p : ℕ} [Fact p.Prime] (la : XD.PlP p) (z : XD.Mp S κ p la)
include hS
omit hS

theorem GlobalTheory.HodgeTateGlobal.chDiv_eq_chern (h5 : adm5 D XD T S κ) {r : ℕ} (x : Fin r → (md XD S κ p la z).Z.LB) {k m : ℕ}
    (hm : k + m = dimFl D.what₂.Tau (XD.shv S κ).N) {H G : MvPolynomial (Vm D.what₂.Tau (XD.shv S κ).N) ℚ}
    (hH : H.IsWeightedHomogeneous (wt D.what₂.Tau (XD.shv S κ).N) k)
    (hG : G.IsWeightedHomogeneous (wt D.what₂.Tau (XD.shv S κ).N) m)
    (h : ∀ Q, (md XD S κ p la z).Z.capDeg (md XD S κ p la z).Z.divP
        ((∑ l, (md XD S κ p la z).Z.c1 (x l) ^ k) * Q) =
      (md XD S κ p la z).Z.capDeg (md XD S κ p la z).Z.divP (evC (md XD S κ p la z) (T.rt S κ p la z) H * Q)) :
    chDiv x k (evC (md XD S κ p la z) (T.rt S κ p la z) G) / ((md XD S κ p la z).cov : ℝ) =
      (XD.shv S κ).chern (C ((Nat.factorial k : ℝ)⁻¹) * collapse D _ (toR H) * collapse D _ (toR G)) := by sorry
