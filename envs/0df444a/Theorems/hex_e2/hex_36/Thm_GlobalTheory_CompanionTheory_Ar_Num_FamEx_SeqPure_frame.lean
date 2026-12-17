-- Prove2me | Theorems.hex_e2.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_SeqPure_frame
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqPure.frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:54:59.327928+00:00
-- url     : https://prove2.me/theorems/e236bdfa-6d0a-528e-8aac-5f77f76ccf51
-- title:
--   Seq Pure: frame
-- statement:
--   The Seq Pure construction uses the frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeChartDualRankBound.lean#L274-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeChartDualRankBound.lean#L274-L282

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_af.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateChartDualActionStatement
import Definitions.hex_9f.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeCmTypeWeight
import Definitions.hex_68.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeChartDualRankBound
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqPure
open Module GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqPure.frame {Ω Li : Type} [Field Ω] [AddCommGroup Li] [Module Ω Li] {r : ℕ} {v : Fin r → Li}
    {V : Submodule Ω Li} (hv : LinearIndependent Ω v) (hs : Submodule.span Ω (Set.range v) = V) :
    (∀ a : Fin r → Ω, ∑ k, a k • v k ∈ V) ∧ (∀ e ∈ V, ∃ a : Fin r → Ω, ∑ k, a k • v k = e) ∧
      ∀ a b : Fin r → Ω, ∑ k, a k • v k = ∑ k, b k • v k → a = b := by sorry
