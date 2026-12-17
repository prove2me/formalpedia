-- Prove2me | Theorems.hex_ed.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_FunPart_idem_qmk
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunPart.idem_qmk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:24:20.570803+00:00
-- url     : https://prove2.me/theorems/edac776e-0f18-5b71-8068-875b3268365d
-- title:
--   Fun Part: idem qmk
-- statement:
--   The Fun Part construction uses the idem qmk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyHodgePrimeCount.lean#L101-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyHodgePrimeCount.lean#L101-L105

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_ae.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MulMemSqOfSmulEqZero
import Definitions.hex_db.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LemmaBTHolds
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_a0.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChange
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_96.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecStalkSpecializesComp
import Definitions.hex_1c.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsDerAtOneCompEndo
import Definitions.hex_56.hex_56.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartRingNoetherianNormalFraction
import Definitions.hex_4e.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartPointInChartDominated
import Definitions.hex_1d.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpMapEqFromSpecStalk
import Definitions.hex_38.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyHodgePrimeCount
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunPart
open GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg GlobalTheory.CompanionTheory.Ar.LieVB GlobalTheory.CompanionTheory.Ar.LieTangent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {F : Type} [Field F] {N p : ℕ}
  (pq : (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)}) →+* F) (sc : F →+ (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)}))
variable {pq sc}

theorem GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunPart.idem_qmk {ε : 𝓞 E} (hε : ∀ u, Ideal.Quotient.mk (Ideal.span {(p : 𝓞 E)}) ε * u = sc (pq u))
    (x : Fin N → 𝓞 E) : idem pq sc (qmk p x) = qmk p (ε • x) := by sorry
