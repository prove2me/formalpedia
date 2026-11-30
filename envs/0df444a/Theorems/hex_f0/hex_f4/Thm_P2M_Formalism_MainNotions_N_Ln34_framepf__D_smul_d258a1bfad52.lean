-- Prove2me | Theorems.hex_f0.hex_f4.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf__D_smul_d258a1bfad52
-- name    : P2M_Formalism_MainNotions_N_Ln34_framepf__D_smul_d258a1bfad52
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:55:38.665865+00:00
-- url     : https://prove2.me/theorems/f0f4e896-448d-5cce-ae0f-2e07a20ba490
-- title:
--   P2 M Formalism Main Notions N Ln34 framepf  D smul d258a1bfad52: P2 M Formalism Main Notions N Ln34 framepf  D smul d258a1bfad52
-- statement:
--   The P2 M Formalism Main Notions N Ln34 framepf  D smul d258a1bfad52 construction uses the P2 M Formalism Main Notions N Ln34 framepf  D smul d258a1bfad52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfAlpha.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfAlpha.lean#L20-L23

import Definitions.hex_7c.hex_d4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfL
import Definitions.hex_cd.hex_ac.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfAlpha
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {T : LocLat G Qp LL O}

theorem P2M_Formalism_MainNotions_N_Ln34_framepf__D_smul_d258a1bfad52 (a : LetA O n) (x : W.DD T) : W.φD T (a • x) = W.φA a • W.φD T x := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«framepf_φD_smul» := P2M_Formalism_MainNotions_N_Ln34_framepf__D_smul_d258a1bfad52
