-- Prove2me | Theorems.hex_e9.hex_15.Thm_P2M_Formalism_MainNotions_N_Ln17_PCutBoundRep__A_lA_664ec499c699
-- name    : P2M_Formalism_MainNotions_N_Ln17_PCutBoundRep__A_lA_664ec499c699
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:03:34.550053+00:00
-- url     : https://prove2.me/theorems/e91517b1-303f-5d06-8133-64356b4cd62f
-- title:
--   P2 M Formalism Main Notions N Ln17 PCut Bound Rep  A l A 664ec499c699: P2 M Formalism Main Notions N Ln17 PCut Bound Rep  A l A 664ec499c699
-- statement:
--   The P2 M Formalism Main Notions N Ln17 PCut Bound Rep  A l A 664ec499c699 construction uses the P2 M Formalism Main Notions N Ln17 PCut Bound Rep  A l A 664ec499c699 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/InFPOfMul.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/InFPOfMul.lean#L24-L25

import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_e5.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InFPOfMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.FrobeniusPowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17 Formalism.MainNotions.N.Ln17.PCutBoundRep
variable (W : LocWach PD LL O v n) {T : LocLat G Qp LL O}

theorem P2M_Formalism_MainNotions_N_Ln17_PCutBoundRep__A_lA_664ec499c699 (k : ℕ) : W.γA W.gam (lA W ^ k) = lA W ^ k := by sorry

alias «Formalism».«MainNotions».«N».«Ln17».«PCutBoundRep».«γA_lA» := P2M_Formalism_MainNotions_N_Ln17_PCutBoundRep__A_lA_664ec499c699
