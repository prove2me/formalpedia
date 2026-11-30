-- Prove2me | Theorems.hex_f0.hex_b4.Thm_Formalism_MainNotions_N_Ln03_Pf_product_frobenius_Q_pow
-- name    : Formalism.MainNotions.N.Ln03.Pf.product_frobenius_Q_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:56:04.482512+00:00
-- url     : https://prove2.me/theorems/f0b44ab3-4074-5b14-a51c-36c41f99e423
-- title:
--   Pf: product frobenius Q pow
-- statement:
--   The Pf construction uses the product frobenius Q pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/FrobeniusCoeffSupportBddBelow.lean#L94-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/FrobeniusCoeffSupportBddBelow.lean#L94-L103

import Definitions.hex_ff.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PrimitiveRootPowPrime
import Definitions.hex_cd.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_CrystallineToDeRhamInjective
import Definitions.hex_6b.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfKapUnit
import Definitions.hex_51.hex_6e.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvLoc
import Definitions.hex_03.hex_60.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvExp
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_64.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_FrobeniusCoeffSupportBddBelow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct Formalism.MainNotions.N.Ln03
open Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {Lb : LevB W} {hR : Ring9 W} {uZ : ℤ_[PD.p]ˣ} {ιZ : ℤ_[PD.p] →+* O}

theorem Formalism.MainNotions.N.Ln03.Pf.product_frobenius_Q_pow (hR : Ring9 W) (m : ℕ) (u : (LetA O n)ˣ) (hu : W.Q = (u : LetA O n) * qP W)
    (i : ℕ) :
    ∏ r ∈ Finset.range i, W.φA^[r] (W.Q ^ m) =
      (∏ r ∈ Finset.range i, W.φA^[r] ((u : LetA O n) ^ m)) *
        (baseIdOf hR).d (∏ r ∈ Finset.range i, (baseIdOf hR).Bs.p r ^ m) := by sorry
