-- Prove2me | Theorems.hex_e7.hex_a8.Thm_P2M_Formalism_MainNotions_N_Ln34_ClassMapPf_classMapPf_mem_Z1D__c34346959b41
-- name    : P2M_Formalism_MainNotions_N_Ln34_ClassMapPf_classMapPf_mem_Z1D__c34346959b41
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:28:31.194971+00:00
-- url     : https://prove2.me/theorems/e7a884f0-fe10-573e-9d67-34b3d7170cbe
-- title:
--   P2 M Formalism Main Notions N Ln34 Class Map Pf class Map Pf mem Z1 D  c34346959b41: P2 M Formalism Main Notions N Ln34 Class Map Pf class Map Pf mem Z1 D  c34346959b41
-- statement:
--   The P2 M Formalism Main Notions N Ln34 Class Map Pf class Map Pf mem Z1 D  c34346959b41 construction uses the P2 M Formalism Main Notions N Ln34 Class Map Pf class Map Pf mem Z1 D  c34346959b41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ClassMapPf.lean#L23-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ClassMapPf.lean#L23-L38

import Definitions.hex_c6.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionFree
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_7e.hex_17.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ClassMapPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.ClassMapPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)

theorem P2M_Formalism_MainNotions_N_Ln34_ClassMapPf_classMapPf_mem_Z1D__c34346959b41 (y z : W.DD T) (hy : y ∈ DelS W T) (hz : z ∈ DelS W T)
    (h : W.γD T W.gamK y - y = W.φD T z - z) : (y, z) ∈ W.wachCocyclesDelta T := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«ClassMapPf».«classMapPf_mem_Z1DΔ» := P2M_Formalism_MainNotions_N_Ln34_ClassMapPf_classMapPf_mem_Z1D__c34346959b41
