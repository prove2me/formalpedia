-- Prove2me | Theorems.hex_e4.hex_0a.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA__A_pow_mem_ada073dfaa29
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA__A_pow_mem_ada073dfaa29
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:05:17.9998+00:00
-- url     : https://prove2.me/theorems/e40a6210-aa65-5138-85e9-30b733db8b67
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series Types A  A pow mem ada073dfaa29: P2 M Formalism Main Notions N Frobenius Power Series Types A  A pow mem ada073dfaa29
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series Types A  A pow mem ada073dfaa29 construction uses the P2 M Formalism Main Notions N Frobenius Power Series Types A  A pow mem ada073dfaa29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/Pi0MemADelta.lean#L244-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/Pi0MemADelta.lean#L244-L252

import Definitions.hex_bf.hex_0f.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCoreT
import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
open Formalism.MainNotions.N.FrobeniusPowerSeries.TypesA
variable (W : LocWach PD LL O v n)
variable {T : LocLat G Qp LL O} {c' : ZMod n} {e M : ℕ} {Λ : LetA O n} {d : ℕ} {b : Fin d → W.DD T}
  {sol : Fin d → ℕ → Fin d → LL}

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA__A_pow_mem_ada073dfaa29 {a : LetA O n} (ha : a ∈ W.AΔ) (s : ℕ) : (W.φA ^ s) a ∈ W.AΔ := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«TypesA».«φA_pow_mem» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA__A_pow_mem_ada073dfaa29
