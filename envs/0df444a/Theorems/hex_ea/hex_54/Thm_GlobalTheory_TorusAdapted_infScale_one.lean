-- Prove2me | Theorems.hex_ea.hex_54.Thm_GlobalTheory_TorusAdapted_infScale_one
-- name    : GlobalTheory.TorusAdapted.infScale_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:47:12.895534+00:00
-- url     : https://prove2.me/theorems/ea541dd1-6742-52a1-954e-a743bb8df19e
-- title:
--   Torus Adapted: inf Scale one
-- statement:
--   The Torus Adapted construction uses the inf Scale one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameDarbouxCoordinates.lean#L84-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameDarbouxCoordinates.lean#L84-L87

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvIInfScaleMul
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_b4.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticExtensionSymplecticCoordinatesStatement
import Definitions.hex_68.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormBaseChangeMatrixStatement
import Definitions.hex_f7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusElementActsOnFrameColumnsStatement
import Definitions.hex_5c.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameExtendsToBlockBasisStatement
import Definitions.hex_14.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticPairingBlockReductionStatement
import Definitions.hex_df.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameDarbouxCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.TorusAdapted

theorem GlobalTheory.TorusAdapted.infScale_one (F : Type) [Field F] [NumberField F] : GlobalTheory.TorusTheta.infScale F 1 = 1 := by sorry
