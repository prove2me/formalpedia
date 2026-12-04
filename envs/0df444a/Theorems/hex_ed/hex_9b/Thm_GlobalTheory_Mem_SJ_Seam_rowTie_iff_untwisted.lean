-- Prove2me | Theorems.hex_ed.hex_9b.Thm_GlobalTheory_Mem_SJ_Seam_rowTie_iff_untwisted
-- name    : GlobalTheory.Mem.SJ.Seam.rowTie_iff_untwisted
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:17:17.869517+00:00
-- url     : https://prove2.me/theorems/ed9b8e88-719b-523c-99f9-b460c62e47f9
-- title:
--   Seam: row Tie iff untwisted
-- statement:
--   The Seam construction uses the row Tie iff untwisted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GoodPartHasComplexCoordinates.lean#L206-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GoodPartHasComplexCoordinates.lean#L206-L231

import Mathlib
import Definitions.hex_92.hex_c5.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsOrth
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_14.hex_4d.Def_Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfHypotheses
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_c4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeOpEqSpanOfFormsTie
import Definitions.hex_6d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeGoodProjectorEqRangeGoodCoordinates
import Definitions.hex_b6.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartHasComplexCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SJ
open Formalism.BasicNotions Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Links NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Bs : DefBase D.what₂.LL} {A : DefAmb Bs}
variable {X : CxData A} {fc : DefSub A → DefFace Bs} {s : Bool}
variable {R : Read D X fc false} {cr : Crd A fc} (M : Seam R cr)
open GlobalTheory.Mem.SJ.Seam

theorem GlobalTheory.Mem.SJ.Seam.rowTie_iff_untwisted (eV : ∀ t, (Fin ((fc X.zs).Df1.nV t) → D.what₂.LL) →ₗ[D.what₂.LL] A.FR t) : M.RowTie eV ↔
    ∃ lam : ℂ, lam ≠ 0 ∧ (∀ F, (lam • M.eRLin) F ∈ X.EEl true) ∧ (∀ e ∈ X.EEl true, ∃ F, (lam • M.eRLin) F = e) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ F, ‖(lam • M.eRLin) F‖ = c * ‖F‖) ∧
      ∀ y : Fin ((fc X.zs).Df1.nV Bs.μ0) → D.what₂.LL,
        X.Θ Bs.μ0 (X.jR Bs.μ0 (eV Bs.μ0 y)) =
          (lam • M.eRLin) (D.what₂.iota D.what₂.mu0 (M.cF (cpt Bs.v0.embedding y))) := by sorry
