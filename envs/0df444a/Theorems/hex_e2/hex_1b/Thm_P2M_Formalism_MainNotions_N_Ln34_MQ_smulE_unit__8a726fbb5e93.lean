-- Prove2me | Theorems.hex_e2.hex_1b.Thm_P2M_Formalism_MainNotions_N_Ln34_MQ_smulE_unit__8a726fbb5e93
-- name    : P2M_Formalism_MainNotions_N_Ln34_MQ_smulE_unit__8a726fbb5e93
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:03:34.662055+00:00
-- url     : https://prove2.me/theorems/e21b3aa4-219a-5720-9cd7-c46dbb91c441
-- title:
--   P2 M Formalism Main Notions N Ln34 MQ smul E unit  8a726fbb5e93: P2 M Formalism Main Notions N Ln34 MQ smul E unit  8a726fbb5e93
-- statement:
--   The P2 M Formalism Main Notions N Ln34 MQ smul E unit  8a726fbb5e93 construction uses the P2 M Formalism Main Notions N Ln34 MQ smul E unit  8a726fbb5e93 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelQPfA.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelQPfA.lean#L47-L49

import Definitions.hex_3d.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpansionFormAll
import Definitions.hex_1e.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.MQ
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
variable {W T}

theorem P2M_Formalism_MainNotions_N_Ln34_MQ_smulE_unit__8a726fbb5e93 (π' : LetA O n) (c : ZMod n) (u : W.EEˣ) (x : LA W T π' c) :
    smulE W T π' c ((u⁻¹ : W.EEˣ) : W.EE) (smulE W T π' c (u : W.EE) x) = x := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«MQ».«smulE_unit'» := P2M_Formalism_MainNotions_N_Ln34_MQ_smulE_unit__8a726fbb5e93
