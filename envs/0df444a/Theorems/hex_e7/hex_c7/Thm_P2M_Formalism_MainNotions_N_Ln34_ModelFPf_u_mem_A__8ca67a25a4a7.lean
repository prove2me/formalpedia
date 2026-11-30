-- Prove2me | Theorems.hex_e7.hex_c7.Thm_P2M_Formalism_MainNotions_N_Ln34_ModelFPf_u_mem_A__8ca67a25a4a7
-- name    : P2M_Formalism_MainNotions_N_Ln34_ModelFPf_u_mem_A__8ca67a25a4a7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:31:37.715544+00:00
-- url     : https://prove2.me/theorems/e7c7509e-ecba-5d9e-9e4c-5117580bfe21
-- title:
--   P2 M Formalism Main Notions N Ln34 Model FPf u mem A  8ca67a25a4a7: P2 M Formalism Main Notions N Ln34 Model FPf u mem A  8ca67a25a4a7
-- statement:
--   The P2 M Formalism Main Notions N Ln34 Model FPf u mem A  8ca67a25a4a7 construction uses the P2 M Formalism Main Notions N Ln34 Model FPf u mem A  8ca67a25a4a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelFPfG.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelFPfG.lean#L62-L67

import Definitions.hex_d8.hex_2e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfF
import Definitions.hex_2d.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_NinLamPf
import Definitions.hex_6a.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdCondition
import Definitions.hex_4c.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.ModelFPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_Ln34_ModelFPf_u_mem_A__8ca67a25a4a7 {Eπ u : LetA O n} (hEΔ : Eπ ∈ W.AΔ) (hnz : ∀ a : LetA O n, a * Eπ = 0 → a = 0)
    (hu : W.γA W.gam Eπ = u * Eπ) : u ∈ W.AΔ := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«ModelFPf».«u_mem_AΔ» := P2M_Formalism_MainNotions_N_Ln34_ModelFPf_u_mem_A__8ca67a25a4a7
