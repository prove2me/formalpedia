-- Prove2me | Theorems.hex_e3.hex_e6.Thm_PositivityTheory_ThKG_Loc_Cone_Fin_schr_comm
-- name    : PositivityTheory.ThKG.Loc.Cone.Fin.schr_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:41:37.595505+00:00
-- url     : https://prove2.me/theorems/e3e686a2-8b18-50f6-b163-f84eb4f20100
-- title:
--   Fin: schr comm
-- statement:
--   The Fin construction uses the schr comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/PureCancel.lean#L113-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/PureCancel.lean#L113-L118

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_1a.hex_39.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensOfEval
import Definitions.hex_7a.hex_2c.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Vaceigen
import Definitions.hex_d3.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Kcompact
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_d6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLocalImageLatticeSupportedAtPlace
import Definitions.hex_37.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeAtFinitePlaceEqIntegralSpanGenerato
import Definitions.hex_10.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzBruhatSchroedingerFixedLocalField
import Definitions.hex_55.hex_7f.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_PureCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Fin
open scoped TensorProduct NNReal Matrix nonZeroDivisors GlobalTheory.VacAny Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LatVac
open GlobalTheory.Doubling (absE)
variable {k κ : Type} [CommRing k] [Invertible (2 : k)] [TopologicalSpace k] [IsTopologicalRing k] [Fintype κ]
  {ψ : AddChar k ℂ}
omit [TopologicalSpace k] [IsTopologicalRing k]

theorem PositivityTheory.ThKG.Loc.Cone.Fin.schr_comm (w w' : (κ → k) × (κ → k)) (φ : (κ → k) → ℂ) :
    schr ψ w (schr ψ w' φ) = ψ (w.1 ⬝ᵥ w'.2 - w'.1 ⬝ᵥ w.2) • schr ψ w' (schr ψ w φ) := by sorry
