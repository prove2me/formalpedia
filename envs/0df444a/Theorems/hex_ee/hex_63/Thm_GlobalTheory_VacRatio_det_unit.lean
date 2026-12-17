-- Prove2me | Theorems.hex_ee.hex_63.Thm_GlobalTheory_VacRatio_det_unit
-- name    : GlobalTheory.VacRatio.det_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:32:00.654953+00:00
-- url     : https://prove2.me/theorems/ee63f7bb-8307-5ac3-9280-44c3d65b36db
-- title:
--   Vac Ratio: det unit
-- statement:
--   The Vac Ratio construction uses the det unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisedVacuaRatioAlgebraicUnitEveryPrime.lean#L79-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisedVacuaRatioAlgebraicUnitEveryPrime.lean#L79-L124

import Mathlib
import Definitions.hex_b5.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIdemEmpty
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeDoubleCosetClassesStabilisers
import Definitions.hex_7a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaFunctionStandardPairSecond
import Definitions.hex_89.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddEigenvectorUniqueUpToUnit
import Definitions.hex_5d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackConstantSqEqDet
import Definitions.hex_98.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOrthonormalBasisFamily
import Definitions.hex_02.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthonormalTransitionDetMulConjEqOne
import Definitions.hex_78.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsTorsionTranslatesCmThetaProduct
import Definitions.hex_16.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumTranslateConjugateJetBound
import Definitions.hex_4d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SphericalPair
import Definitions.hex_12.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedVacuaRatioAlgebraicUnitEveryPrime
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open Formalism.DivisionValues (vw)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.NormSum (Pair Tup)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.BotSmallDict GlobalTheory.NormExact
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.VacRatio

theorem GlobalTheory.VacRatio.det_unit {D : D7} (hG : admG1 D) {N N' r : ℕ} (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
    {b₁ b₂ : Fin r → Matrix (Fin N') (Fin N) D.host.E} (hb₁ : OnB D b₁) (hb₂ : OnB D b₂)
    (h₁ : LocBasis D p (YYl D (stdL D N) (stdL D N')) b₁) (h₂ : LocBasis D p (YYl D (stdL D N) (stdL D N')) b₂) :
    D.host.φ₀ (((Matrix.of fun i j => hYY D (b₂ j) (b₁ i)).det : D.host.K) : D.host.E) ∈ Qbar ∧
      ‖lamC lam (D.host.φ₀ (((Matrix.of fun i j => hYY D (b₂ j) (b₁ i)).det : D.host.K) : D.host.E))‖ = 1 := by sorry
