-- Prove2me | Theorems.hex_df.hex_80.Thm_GlobalTheory_FockBottom_jm_conjTranspose
-- name    : GlobalTheory.FockBottom.jm_conjTranspose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:45:01.16833+00:00
-- url     : https://prove2.me/theorems/df804962-e2b7-5aba-9d5a-8ea39e1f5b3f
-- title:
--   Fock Bottom: jm conj Transpose
-- statement:
--   The Fock Bottom construction uses the jm conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JmConjTranspose.lean#L131-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JmConjTranspose.lean#L131-L132

import Mathlib
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_38.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanPolynomialTensorWeight
import Definitions.hex_78.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactOneParameterLinesOfLieLines
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_08.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JmConjTranspose
import Theorems.hex_73.hex_9b.Thm_GlobalTheory_RealLift_CharTrace_jm_conjTranspose
import Theorems.hex_38.hex_19.Thm_GlobalTheory_UnitaryPolar_jm_conjTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.RealLift Formalism.BasicNotions.TH GlobalTheory.FockBridge
open GlobalTheory GlobalTheory.FockBottom

theorem GlobalTheory.FockBottom.jm_conjTranspose (R S : ℕ) : (Formalism.BasicNotions.TH.Jm R S)ᴴ = Formalism.BasicNotions.TH.Jm R S := by sorry
