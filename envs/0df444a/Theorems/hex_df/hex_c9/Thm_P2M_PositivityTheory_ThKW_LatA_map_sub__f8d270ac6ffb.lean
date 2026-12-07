-- Prove2me | Theorems.hex_df.hex_c9.Thm_P2M_PositivityTheory_ThKW_LatA_map_sub__f8d270ac6ffb
-- name    : P2M_PositivityTheory_ThKW_LatA_map_sub__f8d270ac6ffb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:47:36.539184+00:00
-- url     : https://prove2.me/theorems/dfc9d3b4-aa2d-5c95-979a-66a309a904d9
-- title:
--   P2 M Positivity Theory Th KW Lat A map sub  f8d270ac6ffb: P2 M Positivity Theory Th KW Lat A map sub  f8d270ac6ffb
-- statement:
--   The P2 M Positivity Theory Th KW Lat A map sub  f8d270ac6ffb construction uses the P2 M Positivity Theory Th KW Lat A map sub  f8d270ac6ffb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/SumFourEqTrace.lean#L89-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/SumFourEqTrace.lean#L89-L92

import Mathlib
import Definitions.hex_20.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAFSmulMemLatOF
import Definitions.hex_b1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSelfOfTrivial
import Definitions.hex_1b.hex_ba.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SumFourEqTrace
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil
open GlobalTheory.FinLatF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.LatA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
  {ξ₀ : E} {ψ : AddChar (AF F) ℂ}

theorem P2M_PositivityTheory_ThKW_LatA_map_sub__f8d270ac6ffb {R : Type} [CommRing R] (φ : AEF F E →+* R) (u v : WOF F E nS nT) :
    (u - v).map φ = u.map φ - v.map φ := by sorry

alias «PositivityTheory».«ThKW».«LatA».«map_sub'» := P2M_PositivityTheory_ThKW_LatA_map_sub__f8d270ac6ffb
