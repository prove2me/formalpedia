-- Prove2me | Theorems.hex_f7.hex_3d.Thm_GlobalTheory_ThetaMove_SeamMoves_iop_eq
-- name    : GlobalTheory.ThetaMove.SeamMoves.iop_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:44:29.578209+00:00
-- url     : https://prove2.me/theorems/f73d05be-b6b8-57a6-afd7-cf76511de330
-- title:
--   Seam Moves: iop eq
-- statement:
--   The Seam Moves construction uses the iop eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DeltaNeZero.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DeltaNeZero.lean#L32-L33

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_ba.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostRank
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_7c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InterTransport
import Definitions.hex_e4.hex_53.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoSelfDualAndPeriodLatticesAgreeStatement
import Definitions.hex_b1.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MovedVacuumMemThetaFunctionsAndMovesStatement
import Definitions.hex_1e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticFormIntegralOfSelfDualPeriodLatticesStatement
import Definitions.hex_bf.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DeltaNeZero
import Theorems.hex_f4.hex_4c.Thm_GlobalTheory_ThetaMove_Moved_iop_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
noncomputable section
open GlobalTheory GlobalTheory.ThetaMove GlobalTheory.ThetaMove.SeamMoves
variable {X : Fields} {D : D7} (s : Seam D X) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ)
  (cD : D.what₂.Tau → ℂ)

theorem GlobalTheory.ThetaMove.SeamMoves.iop_eq {a b : ℕ} (Λ₁ Λ₂ : AddSubgroup (TaylorLogMetric.VC D a b)) (G : TaylorLogMetric.VC D a b → ℂ) :
    TaylorLogMetric.Iop D B.tor Λ₁ Λ₂ G = inter (formV (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ)) D.what₂.Tau a b) (TaylorLogMetric.al D B.tor) Λ₁ Λ₂ G := by sorry
