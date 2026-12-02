-- Prove2me | Theorems.hex_ea.hex_61.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DFD_dfd_closure_A__09b17b8ab2bf
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DFD_dfd_closure_A__09b17b8ab2bf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:04:24.95331+00:00
-- url     : https://prove2.me/theorems/ea61fdd2-7818-539a-a568-24d4411bf116
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series DFD dfd closure A  09b17b8ab2bf: P2 M Formalism Main Notions N Frobenius Power Series DFD dfd closure A  09b17b8ab2bf
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series DFD dfd closure A  09b17b8ab2bf construction uses the P2 M Formalism Main Notions N Frobenius Power Series DFD dfd closure A  09b17b8ab2bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DfdPsZero.lean#L68-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DfdPsZero.lean#L68-L74

import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Definitions.hex_2e.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LemGBInImgIff
import Definitions.hex_35.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_AlgebraMapMemInvariants
import Definitions.hex_4e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_PpLeHLD
import Definitions.hex_11.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DfdPsZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.DFD
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DFD_dfd_closure_A__09b17b8ab2bf {x : LetA O n}
    (hx : x ∈ Submonoid.closure {x : LetA O n | ∃ k ≥ 1, x = ps W k}) : x ∈ W.AΔ := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«DFD».«dfd_closure_AΔ» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DFD_dfd_closure_A__09b17b8ab2bf
