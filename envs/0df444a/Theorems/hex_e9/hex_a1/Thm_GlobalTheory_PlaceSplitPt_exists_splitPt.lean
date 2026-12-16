-- Prove2me | Theorems.hex_e9.hex_a1.Thm_GlobalTheory_PlaceSplitPt_exists_splitPt
-- name    : GlobalTheory.PlaceSplitPt.exists_splitPt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T15:42:20.230607+00:00
-- url     : https://prove2.me/theorems/e9a10ac1-6411-5bb3-9366-0007a6c50551
-- title:
--   Place Split Pt: exists split Pt
-- statement:
--   The Place Split Pt construction uses the exists split Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemIntegerIffOfEquiv.lean#L114-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemIntegerIffOfEquiv.lean#L114-L119

import Mathlib
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_WeightedNormColumns
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
import Definitions.hex_07.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapsPreserveSchwartzBruhatAndSurjective
import Definitions.hex_d6.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierBesselThetaCharIntegrandLaws
import Definitions.hex_4c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompIncAAlgebraMap
import Definitions.hex_b6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemIntegerIffOfEquiv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1a.hex_51.Thm_GlobalTheory_FinPl_SplitPoint_exists_splitPt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.PlaceSplitPt
open GlobalTheory.FinPl GlobalTheory.FinPl.SplitPoint GlobalTheory.IdemModTwo GlobalTheory.SplitIdem GlobalTheory.SplitChart GlobalTheory.SplitHecke GlobalTheory.LocMod
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PlaceSplitPt.exists_splitPt : ∀ {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (p : GlobalTheory.LocMod.Place D k), ∃ q : GlobalTheory.FinPl.SplitPt D k, GlobalTheory.LocMod.Place.ofSplitPt q = p := by sorry
