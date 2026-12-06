-- Prove2me | Theorems.hex_f2.hex_f5.Thm_GlobalTheory_ThPShape_red_point
-- name    : GlobalTheory.ThPShape.red_point
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:11:09.649529+00:00
-- url     : https://prove2.me/theorems/f2f5851e-7d3f-5056-b33c-a3054364125e
-- title:
--   Th PShape: red point
-- statement:
--   The Th PShape construction uses the red point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TypePrimeFixedThetaVectorSchrodingerIndicator.lean#L52-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TypePrimeFixedThetaVectorSchrodingerIndicator.lean#L52-L82

import Mathlib
import Definitions.hex_2a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankWeightComponentEq
import Definitions.hex_e5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteThetaLiftLocalVector
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_e8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PadOneMemSecondBlockTriangular
import Definitions.hex_9c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameHeckeIntegralUnitsEqResidueCharProduct
import Definitions.hex_47.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointFrameMatrixAddIntegralReduction
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_f8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypePrimeFixedThetaVectorSchrodingerIndicator
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (FinPl idem SplitProj IsIdemOf IsProjAt adjCo grpCo frCo)
open GlobalTheory.DownLift.GenSplit
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.ThPShape
variable {D : D7}

theorem GlobalTheory.ThPShape.red_point (S T : HSp D) (βS : GL (Fin S.rank) (Formalism.IndefR.Datum.EAf D))
    (βT : GL (Fin T.rank) (Formalism.IndefR.Datum.EAf D)) {v : FinPl D} {φ : SplitProj D v} {e : AE D} (he : IsIdemOf φ e)
    {PP : Pl D.host.E} (hP : IsProjAt φ PP) (r : OI v →+* kP PP)
    (hr3 : ∀ (N : Formalism.IndefR.Datum.EAf D) (hN : N ∈ Formalism.L2.Herm.intAf D.host.F D.host.E),
      ∃ h : GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting.rdE φ N ∈ v.adicCompletionIntegers D.host.F,
        r ⟨GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting.rdE φ N, h⟩ = resS D.host.F PP ⟨N, hN⟩)
    {x : WO S T} (hx : IsHalf (cA D e) x)
    (hint : ∀ a b, adjCo φ S T (frCo φ βS) (frCo φ βT) x a b ∈ v.adicCompletionIntegers D.host.F) :
    IsIntM (frMapAdj S T βS βT x) ∧
      (∀ a b (h : adjCo φ S T (frCo φ βS) (frCo φ βT) x a b ∈ v.adicCompletionIntegers D.host.F),
        redM PP (frMapAdj S T βS βT x) a b = r ⟨_, h⟩) ∧
      ∀ PP', PP' ≠ PP → redM PP' (frMapAdj S T βS βT x) = 0 := by sorry
