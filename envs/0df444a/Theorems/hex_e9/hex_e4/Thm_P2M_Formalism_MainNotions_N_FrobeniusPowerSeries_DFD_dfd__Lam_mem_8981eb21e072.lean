-- Prove2me | Theorems.hex_e9.hex_e4.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DFD_dfd__Lam_mem_8981eb21e072
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DFD_dfd__Lam_mem_8981eb21e072
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:04:25.53914+00:00
-- url     : https://prove2.me/theorems/e9e42659-ca7f-5186-960f-917ea7477d09
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series DFD dfd  Lam mem 8981eb21e072: P2 M Formalism Main Notions N Frobenius Power Series DFD dfd  Lam mem 8981eb21e072
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series DFD dfd  Lam mem 8981eb21e072 construction uses the P2 M Formalism Main Notions N Frobenius Power Series DFD dfd  Lam mem 8981eb21e072 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DfdPsZero.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DfdPsZero.lean#L48-L55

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

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DFD_dfd__Lam_mem_8981eb21e072 (A : ArcP n) (a : ZMod n) (e : ℕ) :
    W.φA (abelian₂ W A a e) ∈ Submonoid.closure {x : LetA O n | ∃ k ≥ 1, x = ps W k} := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«DFD».«dfd_φLam_mem» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DFD_dfd__Lam_mem_8981eb21e072
