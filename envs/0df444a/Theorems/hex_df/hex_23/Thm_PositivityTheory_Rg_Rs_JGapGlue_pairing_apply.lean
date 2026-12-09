-- Prove2me | Theorems.hex_df.hex_23.Thm_PositivityTheory_Rg_Rs_JGapGlue_pairing_apply
-- name    : PositivityTheory.Rg.Rs.JGapGlue.pairing_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T00:45:20.311777+00:00
-- url     : https://prove2.me/theorems/df23d9c5-1a5c-5654-8531-72fa2a144ceb
-- title:
--   JGap Glue: pairing apply
-- statement:
--   The JGap Glue construction uses the pairing apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/GapPairings/GapGlue.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/GapPairings/GapGlue.lean#L33-L34

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_f1.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRightHaarMeasure
import Definitions.hex_de.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_GapPairings_GapGlue
import Theorems.hex_1d.hex_36.Thm_Formalism_FrobeniusOrbits_Principal_pairing
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep.CuspidalL2GL
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.JGapGlue
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem PositivityTheory.Rg.Rs.JGapGlue.pairing_apply {X W : Type} [AddCommGroup X] [Module ℂ X] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (F : X →ₗ[ℂ] W) (x y : X) : pairing F x y = inner ℂ (F y) (F x) := by sorry
