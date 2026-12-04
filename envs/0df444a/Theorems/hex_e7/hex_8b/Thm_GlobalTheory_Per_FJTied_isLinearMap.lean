-- Prove2me | Theorems.hex_e7.hex_8b.Thm_GlobalTheory_Per_FJTied_isLinearMap
-- name    : GlobalTheory.Per.FJTied.isLinearMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:54:37.39605+00:00
-- url     : https://prove2.me/theorems/e78b0ad9-0af2-5c5a-a1eb-a08e79f949c1
-- title:
--   FJTied: is Linear Map
-- statement:
--   The FJTied construction uses the is Linear Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/IsBesPosOfBesselTied.lean#L591-L600
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/IsBesPosOfBesselTied.lean#L591-L600

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_08.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OffCharsSeparates
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices (gramA gramInvA idemFin idemInf IsProbPair)
open GlobalTheory.BesselCompare (eMat)
open GlobalTheory.WeilTieCompare (kap kapT IsChange)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Per
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : ThetaX D} {T : ThetaTied D X} {Wl : WeilTied D X T}
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}

theorem GlobalTheory.Per.FJTied.isLinearMap (J : FJTied Wl) (hI : FJInt D)
    (hN : ∀ (B : HSp D) (ρ : ℕ) (e : Matrix (Fin B.rank) (Fin ρ) D.host.E), IsIsoSub B e → ∃ ν 𝓝, IsUnitN B e ν 𝓝)
    (t j : ℕ) (hj : j < D.R.m) (ho : Odd j) {μ 𝓕} (hv : IsVolPair D (X.Xs t j) μ 𝓕)
    (p : X.Pos (X.Xs t j) (X.Ys t j) (X.iXYs t j)) (φ F) : IsLinearMap ℂ fun σ => X.Bj t j p σ φ F := by sorry
