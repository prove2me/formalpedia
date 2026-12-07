-- Prove2me | Theorems.hex_fa.hex_50.Thm_GlobalTheory_LeviHC_MultiCentre_adjoin_le_centralizer
-- name    : GlobalTheory.LeviHC.MultiCentre.adjoin_le_centralizer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:06:16.734223+00:00
-- url     : https://prove2.me/theorems/fa5004ed-406f-56d8-a937-14d26fd82bfe
-- title:
--   Multi Centre: adjoin le centralizer
-- statement:
--   The Multi Centre construction uses the adjoin le centralizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentreGeneratedByGelfand.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentreGeneratedByGelfand.lean#L22-L24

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

theorem GlobalTheory.LeviHC.MultiCentre.adjoin_le_centralizer {S T : Set A} (h : ∀ x ∈ S, ∀ y ∈ T, y * x = x * y) :
    Algebra.adjoin ℂ S ≤ Subalgebra.centralizer ℂ T := by sorry
