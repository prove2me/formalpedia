-- Prove2me | Theorems.hex_fe.hex_05.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_LForm_holoOn_congr__93c4af6d0c5c
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_LForm_holoOn_congr__93c4af6d0c5c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:31:09.320037+00:00
-- url     : https://prove2.me/theorems/fe054dcf-393f-55cf-bf95-b033b202d3e6
-- title:
--   P2 M Global Theory Companion Theory Ar PB WSq Sec LForm holo On congr  93c4af6d0c5c: P2 M Global Theory Companion Theory Ar PB WSq Sec LForm holo On congr  93c4af6d0c5c
-- statement:
--   The P2 M Global Theory Companion Theory Ar PB WSq Sec LForm holo On congr  93c4af6d0c5c construction uses the P2 M Global Theory Companion Theory Ar PB WSq Sec LForm holo On congr  93c4af6d0c5c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EqOfOrbitNormal.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EqOfOrbitNormal.lean#L20-L22

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_3b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryTwistMinorOtherStepsStatement
import Definitions.hex_88.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedAtlasCompatibilityStatement
import Definitions.hex_0a.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HoloOnDivCongr
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_63.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EqOfOrbitNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.LForm
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}

theorem P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_LForm_holoOn_congr__93c4af6d0c5c {V : Set X} {f g : X → ℂ} (hV : IsOpen V) (h : A.HoloOn V f)
    (hfg : ∀ w ∈ V, g w = f w) : A.HoloOn V g := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«PB».«WSq».«Sec».«LForm».«holoOn_congr'» := P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_LForm_holoOn_congr__93c4af6d0c5c
