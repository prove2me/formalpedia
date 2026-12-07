-- Prove2me | Theorems.hex_f5.hex_0c.Thm_GlobalTheory_LeviHC_MultiCentre_gelfA_mem_adjoin
-- name    : GlobalTheory.LeviHC.MultiCentre.gelfA_mem_adjoin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:06:18.538235+00:00
-- url     : https://prove2.me/theorems/f50cdf39-d14a-5c6b-845d-11a688614555
-- title:
--   Multi Centre: gelf A mem adjoin
-- statement:
--   The Multi Centre construction uses the gelf A mem adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentreGeneratedByGelfand.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentreGeneratedByGelfand.lean#L14-L20

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_f0.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreGeneratedByGelfand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.MultiCentre
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

theorem GlobalTheory.LeviHC.MultiCentre.gelfA_mem_adjoin (E : Fin n → Fin n → A) (k : ℕ) :
    GlobalTheory.SmoothForms.gelfA E k ∈ Algebra.adjoin ℂ (genSet E) := by sorry
