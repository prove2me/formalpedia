-- Prove2me | Theorems.hex_db.hex_96.Thm_P2M_GlobalTheory_CompanionTheory_Ar_abelian__LevelModel_levelLaws_of_lawsM_d3c506be29a2
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_abelian__LevelModel_levelLaws_of_lawsM_d3c506be29a2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:21:11.124625+00:00
-- url     : https://prove2.me/theorems/db96b283-e302-5d18-9915-2d0e19137cb7
-- title:
--   P2 M Global Theory Companion Theory Ar abelian  Level Model level Laws of laws M d3c506be29a2: P2 M Global Theory Companion Theory Ar abelian  Level Model level Laws of laws M d3c506be29a2
-- statement:
--   The P2 M Global Theory Companion Theory Ar abelian  Level Model level Laws of laws M d3c506be29a2 construction uses the P2 M Global Theory Companion Theory Ar abelian  Level Model level Laws of laws M d3c506be29a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/NormEmbeddingHostFormConstantEq.lean#L79-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/NormEmbeddingHostFormConstantEq.lean#L79-L95

import Mathlib
import Definitions.hex_98.hex_f4.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AbsAZero
import Definitions.hex_3d.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_ExistsCtxOkOfPins
import Definitions.hex_35.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelSubgroup
import Definitions.hex_90.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniformisationDictionaryCharacterLaws
import Definitions.hex_3c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMemberDictionaryContextGoodEmbedding
import Definitions.hex_2f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NonemptyFrPtComplex
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_VolPairExAndFinVol
import Definitions.hex_a1.hex_cf.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NormEmbeddingHostFormConstantEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.abelian₂ GlobalTheory.CompanionTheory.Ar.abelian₂.LevelModel
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.Member Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped Matrix TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_GlobalTheory_CompanionTheory_Ar_abelian__LevelModel_levelLaws_of_lawsM_d3c506be29a2 {D : D7} (T : Core D) (h : LawsM T) (j : ℕ) (hj : InR D j)
    (dict : ∀ σ : T.Q.c.F →+* ℂ, GA D (D.sp.W j) → Σ k, Frame ((T.U j σ).X k).Ψ D.R.r)
    (hd : ∀ σ, GoodEmb T.Q.c σ → HEq (dict σ) (T.dict j σ)) : LevelLaws (T.U j) (D.sp.W j) dict := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«abelian₂».«LevelModel».«levelLaws_of_lawsM» := P2M_GlobalTheory_CompanionTheory_Ar_abelian__LevelModel_levelLaws_of_lawsM_d3c506be29a2
