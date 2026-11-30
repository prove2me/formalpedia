-- Prove2me | Theorems.hex_f1.hex_f2.Thm_BookProof_QgTruncationResolvent_starobinsky_qgContinuum_momentumCutoff_flow_convergence
-- name    : BookProof.QgTruncationResolvent.starobinsky_qgContinuum_momentumCutoff_flow_convergence
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T22:57:24.851598+00:00
-- url     : https://prove2.me/theorems/f1f2c35e-b842-4eea-b842-07d907199701
-- title:
--   `BookProof.QgTruncationResolvent.starobinsky_qgContinuum_momentumCutoff_flow_convergence` (M alpha : ℝ) (halpha : 0 < alpha) (g : ℝ) : ∃ (T : UnboundedSelfAdjoint (Sec CMode)) (S :
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgTruncationResolvent`.
--
--   `BookProof.QgTruncationResolvent.starobinsky_qgContinuum_momentumCutoff_flow_convergence` (M alpha : ℝ) (halpha : 0 < alpha) (g : ℝ) : ∃ (T : UnboundedSelfAdjoint (Sec CMode)) (S : ℕ → UnboundedSelfAdjoint (Sec CMode)), IsSelfAdjointExtension (secHam (starobinskyWall M alpha halpha) (qgContinuumModes g)) T.op ∧ (∀ n, IsSelfAdjointExtension (secHam (starobinskyWall M alpha halpha) (truncModes (qgContinuumModes g) (momWindow n))) (S n).op) ∧ StrongResolventConvergence T S ∧ ∀ (v : Sec CMode) (T₀ : ℝ), 0 ≤ T₀ → TendstoUniformlyOn (fun n t => (S n).stoneU t v) (fun t => T.stoneU t v) atTop (Set.Icc (-T₀) T₀) ∧ ∀ t : ℝ, Tendsto (fun n => (S n).stoneU t v) atTop (𝓝 (T.stoneU t v))
--
--   Formalization note: Lean 4 identifier `BookProof.QgTruncationResolvent.starobinsky_qgContinuum_momentumCutoff_flow_convergence`.

-- Generated from ChapterQgTruncationResolvent.lean — theorem BookProof.QgTruncationResolvent.starobinsky_qgContinuum_momentumCutoff_flow_convergence
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Mathlib
import Definitions.hex_e2.hex_f9.Def_ChapterQgTruncationResolvent
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
import Definitions.hex_be.hex_87.Def_ChapterStoneUnitary
import Definitions.hex_78.hex_d5.Def_ChapterQgTimeIndependentFlow
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_75.hex_4b.Def_ChapterQgContinuumModeInstance
open BookProof.EsaClosure
open BookProof.ChapterSirkTrotterKato
open BookProof.ChapterStoneResolvent
open BookProof.ChapterStoneResolvent
open BookProof.QgTruncationResolvent



open Filter Topology
open BookProof.FarisLavine BookProof.EsaClosure BookProof.StoneBridge
open BookProof.ChapterStoneResolvent BookProof.ChapterSirkTrotterKato
open BookProof.QgOuterFockCoreFL BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.ScalaronEsa BookProof.DirectSumEsa
open BookProof.QgContinuumModeInstance

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable {ι : Type*}
variable (W : WallPot) (Q : QgModeData ι)

theorem BookProof.QgTruncationResolvent.starobinsky_qgContinuum_momentumCutoff_flow_convergence (M alpha : ℝ)
    (halpha : 0 < alpha) (g : ℝ) :
    ∃ (T : UnboundedSelfAdjoint (Sec CMode)) (S : ℕ → UnboundedSelfAdjoint (Sec CMode)),
      IsSelfAdjointExtension
          (secHam (starobinskyWall M alpha halpha) (qgContinuumModes g)) T.op ∧
        (∀ n, IsSelfAdjointExtension (secHam (starobinskyWall M alpha halpha)
          (truncModes (qgContinuumModes g) (momWindow n))) (S n).op) ∧
        StrongResolventConvergence T S ∧
        ∀ (v : Sec CMode) (T₀ : ℝ), 0 ≤ T₀ →
          TendstoUniformlyOn (fun n t => (S n).stoneU t v) (fun t => T.stoneU t v) atTop
              (Set.Icc (-T₀) T₀) ∧
            ∀ t : ℝ, Tendsto (fun n => (S n).stoneU t v) atTop (𝓝 (T.stoneU t v)) := by sorry
