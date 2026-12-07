-- Prove2me | Theorems.hex_fa.hex_4c.Thm_GlobalTheory_LocFrame_ext_by_one_mul
-- name    : GlobalTheory.LocFrame.ext_by_one_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T20:54:28.023234+00:00
-- url     : https://prove2.me/theorems/fa4c86b8-a92f-51cc-b9ed-7ebfbb24d52c
-- title:
--   Loc Frame: ext by one mul
-- statement:
--   The Loc Frame construction uses the ext by one mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/IsHermitianAuxiliaryVectorSystemBesselVectors.lean#L53-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/IsHermitianAuxiliaryVectorSystemBesselVectors.lean#L53-L60

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_56.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FourierJacobiAverage
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_75.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfMemSB
import Definitions.hex_b1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExDownExUpAndExUpExDown
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAdelicCharacterLocalComponentNeOne
import Definitions.hex_13.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemLevelFunOfIsAutFun
import Definitions.hex_e6.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsHermitianAuxiliaryVectorSystemBesselVectors
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SplitWeil
open GlobalTheory.AdelicU (splitProj compFin splitEquiv splitEquivIn splitHom isCMExt_host)
open GlobalTheory.EmbChart (tensAt atPlace idem)
open GlobalTheory.StepData (LatFrame reGL)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocFrame
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)}
variable {F E K : Type} [CommRing F] [CommRing E] [CommRing K] [Algebra F E] [Algebra F K] (τ : E →ₐ[F] K)
  {l m : Type} [Fintype l] [Fintype m]

theorem GlobalTheory.LocFrame.ext_by_one_mul {m' n c : Type} [Fintype m'] [Fintype n] [Fintype c] [DecidableEq m] [DecidableEq m'] [DecidableEq c]
    {J : Matrix m m' K} {P : Matrix m' m K} {G : Matrix m' m' K} {Γ : Matrix m' n K} {g : Matrix n n K} {B : Matrix m c K}
    (h1 : P * J = 1) (h2 : P * B = 0) (h3 : G * Γ = Γ * g) :
    (1 + J * (G - 1) * P) * fromCols (J * Γ) B =
      fromCols (J * Γ) B * (fromBlocks g 0 0 1 : Matrix (n ⊕ c) (n ⊕ c) K) := by sorry
