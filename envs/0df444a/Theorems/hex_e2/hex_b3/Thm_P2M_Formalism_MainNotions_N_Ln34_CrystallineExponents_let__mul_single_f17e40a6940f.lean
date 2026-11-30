-- Prove2me | Theorems.hex_e2.hex_b3.Thm_P2M_Formalism_MainNotions_N_Ln34_CrystallineExponents_let__mul_single_f17e40a6940f
-- name    : P2M_Formalism_MainNotions_N_Ln34_CrystallineExponents_let__mul_single_f17e40a6940f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:04:33.128399+00:00
-- url     : https://prove2.me/theorems/e2b39453-598a-5ccd-9d7f-dfc3c03cb5c4
-- title:
--   P2 M Formalism Main Notions N Ln34 Crystalline Exponents let  mul single f17e40a6940f: P2 M Formalism Main Notions N Ln34 Crystalline Exponents let  mul single f17e40a6940f
-- statement:
--   The P2 M Formalism Main Notions N Ln34 Crystalline Exponents let  mul single f17e40a6940f construction uses the P2 M Formalism Main Notions N Ln34 Crystalline Exponents let  mul single f17e40a6940f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ConstantCoeffQZeroEqP.lean#L104-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ConstantCoeffQZeroEqP.lean#L104-L109

import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_34.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExistsInfFilVEqBot
import Definitions.hex_d0.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ConstantCoeffQZeroEqP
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_Ln34_CrystallineExponents_let__mul_single_f17e40a6940f (c : ZMod n) (a : PowerSeries O) :
    (letπ : LetA O n) * Pi.single c a = Pi.single c (PowerSeries.X * a) := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«CrystallineExponents».«letπ_mul_single» := P2M_Formalism_MainNotions_N_Ln34_CrystallineExponents_let__mul_single_f17e40a6940f
