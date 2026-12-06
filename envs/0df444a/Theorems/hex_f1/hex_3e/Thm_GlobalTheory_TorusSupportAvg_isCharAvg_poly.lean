-- Prove2me | Theorems.hex_f1.hex_3e.Thm_GlobalTheory_TorusSupportAvg_isCharAvg_poly
-- name    : GlobalTheory.TorusSupportAvg.isCharAvg_poly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:52:50.739351+00:00
-- url     : https://prove2.me/theorems/f13e861d-af97-5f7a-aa94-cc1c75bf0fe8
-- title:
--   Torus Support Avg: is Char Avg poly
-- statement:
--   The Torus Support Avg construction uses the is Char Avg poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankDeficientSchwartzAverage.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankDeficientSchwartzAverage.lean#L49-L58

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_24.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergPreservesSchwartzB
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankDeficientSchwartzAverage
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.TorusSupportAvg
variable {K V Ω : Type} [AddCommGroup K] [AddCommGroup V]

theorem GlobalTheory.TorusSupportAvg.isCharAvg_poly (ψ : AddChar K ℂ) (G : V →+ (Ω → K)) (P : Polynomial ℂ) (hP : P.eval 1 = 1) (w₀ : V) :
    IsCharAvg ψ G (fun Y => P.eval (ψ (G w₀ Y))) := by sorry
