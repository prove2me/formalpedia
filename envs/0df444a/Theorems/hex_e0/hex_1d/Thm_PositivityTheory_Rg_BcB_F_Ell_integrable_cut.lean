-- Prove2me | Theorems.hex_e0.hex_1d.Thm_PositivityTheory_Rg_BcB_F_Ell_integrable_cut
-- name    : PositivityTheory.Rg.BcB.F.Ell.integrable_cut
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T05:42:41.682324+00:00
-- url     : https://prove2.me/theorems/e01dea23-5534-520e-bf55-5ed17a318988
-- title:
--   Ell: integrable cut
-- statement:
--   The Ell construction uses the integrable cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/IntegrableCut.lean#L84-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/IntegrableCut.lean#L84-L111

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_b6.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelDiagonalIntegrableHolds
import Definitions.hex_64.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_ContinuousEmbInf
import Definitions.hex_ae.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_EllFormula2J
import Definitions.hex_4e.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_IntegrableCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical ENNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.Ell
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem PositivityTheory.Rg.BcB.F.Ell.integrable_cut (D : Dom E a b) {τ : ℝ} (hτ : 0 ≤ τ) (φ : H E a b → ℂ) (hφ : IsTestH φ) :
    Integrable (fun x : H E a b => chiT τ x.1 * chiT τ x.2 * kerTw2 φ x x) D.ν := by sorry
