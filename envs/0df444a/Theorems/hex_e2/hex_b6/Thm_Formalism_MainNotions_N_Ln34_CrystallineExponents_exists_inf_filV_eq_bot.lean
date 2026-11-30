-- Prove2me | Theorems.hex_e2.hex_b6.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_exists_inf_filV_eq_bot
-- name    : Formalism.MainNotions.N.Ln34.CrystallineExponents.exists_inf_filV_eq_bot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:35:48.721967+00:00
-- url     : https://prove2.me/theorems/e2b62e87-738c-4d73-bac0-ef3a2c565529
-- title:
--   Crystalline Exponents: exists inf fil V eq bot
-- statement:
--   The Crystalline Exponents construction uses the exists inf fil V eq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ExistsInfFilVEqBot.lean#L412-L431
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ExistsInfFilVEqBot.lean#L412-L431

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_34.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExistsInfFilVEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.CrystallineExponents
open Module
open Formalism.WeaklyAdmissibleFiltrations TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]

theorem Formalism.MainNotions.N.Ln34.CrystallineExponents.exists_inf_filV_eq_bot (D : Submodule LL (V ⊗[Qp] BdR)) [FiniteDimensional LL D] :
    ∃ a : ℤ, D ⊓ FilV PD (LL := LL) (V := V) a = ⊥ := by sorry
