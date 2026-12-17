-- Prove2me | Theorems.hex_fc.hex_3d.Thm_GlobalTheory_DarbImage_pure_add
-- name    : GlobalTheory.DarbImage.pure_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:26:02.790841+00:00
-- url     : https://prove2.me/theorems/fc3d073a-0d48-5511-9387-61025da4f7c4
-- title:
--   Darb Image: pure add
-- statement:
--   The Darb Image construction uses the pure add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeesawWeilFactorization.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeesawWeilFactorization.lean#L30-L33

import Mathlib
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DarbouxModelAlgebraicVectorsLeAdelicSchwartzStatement
import Definitions.hex_7a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilDoublingFactorStatement
import Definitions.hex_09.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilZetaUnramifiedStatement
import Definitions.hex_25.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilZetaGlobalStatement
import Definitions.hex_be.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianThetaImagesAlgebraicStatement
import Definitions.hex_26.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilZetaContinuationStatement
import Definitions.hex_72.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilZetaFunctionalStatement
import Definitions.hex_91.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockAlgebraicThetaVectorsStableLineDerivativeStatement
import Definitions.hex_d1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilFactorization
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b2.hex_0c.Thm_GlobalTheory_Ker_FockAlg_pure_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.DarbImage
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.DarbImage.pure_add {κ : Type} [Fintype κ] (f g : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.SInf F κ)
    (φ : ∀ v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F, (κ → Fv F v) → ℂ) :
    GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure (f + g) φ = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ + GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure g φ := by sorry
