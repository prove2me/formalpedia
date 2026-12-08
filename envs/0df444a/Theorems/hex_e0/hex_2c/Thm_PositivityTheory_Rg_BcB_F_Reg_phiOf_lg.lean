-- Prove2me | Theorems.hex_e0.hex_2c.Thm_PositivityTheory_Rg_BcB_F_Reg_phiOf_lg
-- name    : PositivityTheory.Rg.BcB.F.Reg.phiOf_lg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:42:59.096892+00:00
-- url     : https://prove2.me/theorems/e02cc7c4-5026-5af5-a25a-ed6f8f45d99d
-- title:
--   Reg: phi Of lg
-- statement:
--   The Reg construction uses the phi Of lg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/NrmLCharpoly.lean#L79-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/NrmLCharpoly.lean#L79-L85

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_7a.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_PAdelEqOf
import Definitions.hex_3a.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_PTranslAd
import Definitions.hex_88.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_PPolEq
import Definitions.hex_bf.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportOfTwist
import Definitions.hex_58.hex_44.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PTestJ
import Definitions.hex_64.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_ContinuousEmbInf
import Definitions.hex_99.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_HasCompactSupportOfSection
import Definitions.hex_8d.hex_32.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_NrmLCharpoly
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg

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
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.Reg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n a b : ℕ}
open PositivityTheory.Rg.Tf.Loc (twConj)

theorem PositivityTheory.Rg.BcB.F.Reg.phiOf_lg {m : ℕ} {M : KMod m} (Tθ : M.V →L[ℂ] M.V) {k : Mat m → (M.V →L[ℂ] M.V)} (c T : ℝ)
    (hk : ∀ y ∈ GLs m, c * (1 + T) < lg y → k y = 0) (y : G m) (hy : phiOf M Tθ k y ≠ 0) : lg y.val ≤ c * (1 + T) := by sorry
