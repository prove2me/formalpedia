-- Prove2me | Theorems.hex_fe.hex_a9.Thm_GlobalTheory_ThetaMove_thInd_eq
-- name    : GlobalTheory.ThetaMove.thInd_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:42:37.448743+00:00
-- url     : https://prove2.me/theorems/fea9ecf1-aa70-50a7-b658-d01d8e7e8353
-- title:
--   Theta Move: th Ind eq
-- statement:
--   The Theta Move construction uses the th Ind eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemMulLatIff.lean#L234-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemMulLatIff.lean#L234-L284

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_7a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralDensEqZero
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_75.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerOComponents
import Definitions.hex_dc.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SmulMemLocPPerO
import Definitions.hex_32.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSdLatTwOExpS
import Definitions.hex_e6.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsNatMulIntegral
import Definitions.hex_96.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqProdLocP
import Definitions.hex_f4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CrdSurjective
import Definitions.hex_93.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexLocPNeZero
import Definitions.hex_e0.hex_34.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsTransvSurjInv
import Definitions.hex_a6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiIndEqInter
import Definitions.hex_f4.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SignedLiftWEq
import Definitions.hex_05.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatSumReindexOfLeSup
import Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetOpIdentityOfEntire
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_28.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitOfConjPNe
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
import Definitions.hex_8c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnderEqIffMapLe
import Definitions.hex_6a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLocalIdele
import Definitions.hex_f8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelNotMemRowSG
import Definitions.hex_bf.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DeltaNeZero
import Definitions.hex_b8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemMulLatIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.ThetaMove
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
variable {X : Fields} {A : Amb X} {a b : ℕ} {S : Finset (HeightOneSpectrum (𝓞 X.E))}

theorem GlobalTheory.ThetaMove.thInd_eq (hA : Moves A a b) (hS : ∀ P ∈ S, conjPrime₂ P ∉ S) (hU : A.AAUnit S)
    {N G : Submodule (𝓞 X.E) (Sp X.E a)} {N' G' : Submodule (𝓞 X.E) (Sp X.E b)} (h : IsSdLat N) (h' : IsSdLat N') (g : IsSdLat G)
    (g' : IsSdLat G') {c : ℕ} (hc : 0 < c) (hD : Dom S (perO A.AA G G') (perO A.AA N (twist₂ N' c (expS S)))) {x t : HomE X.E a b}
    (ht : t ∈ perO A.AA G G') (htx : t - x ∈ mulLat c (homAt S N N')) (z : VCx X.Tau a b) :
    (A.chiF a b N N')⁻¹ * A.thInd S N N' c x z =
      ((Real.sqrt ((perO A.AA N (twist₂ N' c (expS S))).toAddSubgroup.relIndex (perO A.AA N N').toAddSubgroup : ℕ) : ℝ) : ℂ)⁻¹ *
        (alV A.d A.sc (embH (X.embC A.σ₀) A.δ t) *
          opU (Formalism.L2.Ker.HV A.sc) (-(embH (X.embC A.σ₀) A.δ t)) (vac A N (twist₂ N' c (expS S))) z) := by sorry
