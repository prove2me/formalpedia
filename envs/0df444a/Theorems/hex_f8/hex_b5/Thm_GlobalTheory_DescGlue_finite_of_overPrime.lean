-- Prove2me | Theorems.hex_f8.hex_b5.Thm_GlobalTheory_DescGlue_finite_of_overPrime
-- name    : GlobalTheory.DescGlue.finite_of_overPrime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:43:58.03982+00:00
-- url     : https://prove2.me/theorems/f8b53872-aa88-5125-b2bc-3e7e1ff3ad34
-- title:
--   Desc Glue: finite of over Prime
-- statement:
--   The Desc Glue construction uses the finite of over Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GlueIntegralDecompositionsOverRationalPrime.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GlueIntegralDecompositionsOverRationalPrime.lean#L20-L28

import Mathlib
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_3c.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RationalRayLevels
import Definitions.hex_22.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPartitionOneIntegralAtPlaces
import Definitions.hex_00.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitScalarSmulCoreIntegralAdelicFormPlacesStatement
import Definitions.hex_0f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelFormCompatBaseEmbedding
import Definitions.hex_83.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlueIntegralDecompositionsOverRationalPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.CoverRead
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DescGlue
open GlobalTheory.IndefiniteRowSideFullHecke.TwistSeries

theorem GlobalTheory.DescGlue.finite_of_overPrime {L : Type} [Field L] [NumberField L] (l : ℕ) (hl : l.Prime)
    (S : Set (HeightOneSpectrum (𝓞 L))) (h : OverPrime l S) : S.Finite := by sorry
