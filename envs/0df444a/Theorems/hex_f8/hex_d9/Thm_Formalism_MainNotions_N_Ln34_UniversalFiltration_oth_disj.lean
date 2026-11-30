-- Prove2me | Theorems.hex_f8.hex_d9.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_oth_disj
-- name    : Formalism.MainNotions.N.Ln34.UniversalFiltration.oth_disj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:01:24.333139+00:00
-- url     : https://prove2.me/theorems/f8d9ae56-edc2-50db-99e6-ee4a5e2d7ebe
-- title:
--   Universal Filtration: oth disj
-- statement:
--   The Universal Filtration construction uses the oth disj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/OthDisj.lean#L24-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/OthDisj.lean#L24-L51

import Definitions.hex_45.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FinrankMapMkQ
import Definitions.hex_04.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfC
import Definitions.hex_fe.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrMultVOfNotJump
import Definitions.hex_02.hex_9c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_OthDisj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalFiltration
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34
open scoped TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)

theorem Formalism.MainNotions.N.Ln34.UniversalFiltration.oth_disj [CharZero Qp] [FiniteDimensional Qp K] (τ : K →ₐ[Qp] LL) :
    Disjoint (DdRE PD ρ τ) (⨆ (τ' : K →ₐ[Qp] LL) (_ : τ' ≠ τ), DdRE PD ρ τ') := by sorry
