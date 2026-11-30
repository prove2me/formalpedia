-- Prove2me | Theorems.hex_fe.hex_02.Thm_Formalism_MainNotions_AuxiliaryNormPrimes_family_moment_of_frames
-- name    : Formalism.MainNotions.AuxiliaryNormPrimes.family_moment_of_frames
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:00:07.736465+00:00
-- url     : https://prove2.me/theorems/fe021bb9-0e74-4487-a56b-94500aff08f7
-- title:
--   Auxiliary Norm Primes: family moment of frames
-- statement:
--   The Auxiliary Norm Primes construction uses the family moment of frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/AbsoluteAmplitudeSecondOfSource.lean#L699-L712
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/AbsoluteAmplitudeSecondOfSource.lean#L699-L712

import Mathlib
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField Formalism.BasicNotions Formalism.MainNotions.S.Lat Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge
open scoped ENNReal
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Cg cb Cu cT CT C0 C1 : ℝ)

theorem Formalism.MainNotions.AuxiliaryNormPrimes.family_moment_of_frames (Ch Cβ Cs Cq0 Cr C2 : ℝ) (hCh : 0 ≤ Ch) (hβ : 1 ≤ Cβ) (h93 : OnePlaceEstimates.FamilySubmultiplicativeNorm Fm Ch Cs Cq0 Cr C2)
    (hMom : ∀ Cg cb Cu cT CT C0 : ℝ, ∀ Cn, Formalism.MainNotions.S.OwnEv Fm fun C' Cl x i =>
      MomNormR (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 Cn) (hS : ∀ x (i : Fm.Ix x), MuSHaar (Fm.D x i))
    (hStd : ∀ Cs Cs', Formalism.MainNotions.S.OwnEv Fm fun C' Cl x i =>
      StdOfHyp (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 Ch Cs Cs' Cβ)
    (hTF : Formalism.MainNotions.S.OwnEv Fm fun C' Cl x i => TFrameOfHyp (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0)
    (hRg : ∀ Cn Cq, Formalism.MainNotions.S.OwnEv Fm fun C' Cl x i =>
      RangeOfHyp (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 Cs Cn Cq Cq0 Cr) :
    AuxiliaryNormPrimes.FamilyArchimedeanMomentBound Fm Cg cb Cu cT CT C0 C1 := by sorry
