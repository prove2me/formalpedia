-- Prove2me | Theorems.hex_fb.hex_cf.Thm_PositivityTheory_Rg_BcB_F_Eig_IndexUAAux_mem_IwU_iff
-- name    : PositivityTheory.Rg.BcB.F.Eig.IndexUAAux.mem_IwU_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T23:12:10.763923+00:00
-- url     : https://prove2.me/theorems/fbcfa8fd-9ecb-50c6-b0c2-5b270c502311
-- title:
--   Index UAAux: mem Iw U iff
-- statement:
--   The Index UAAux construction uses the mem Iw U iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertEigenvalues/IndexUA.lean#L145-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertEigenvalues/IndexUA.lean#L145-L187

import Definitions.hex_19.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_EigInert
import Definitions.hex_6f.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_JacquetLemma
import Definitions.hex_10.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealWeight
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued
import Definitions.hex_d8.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertEigenvalues_IndexUA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.BCT GlobalTheory.BorelUMod GlobalTheory.LGrp
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.F.Eig.IndexUAAux
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}

theorem PositivityTheory.Rg.BcB.F.Eig.IndexUAAux.mem_IwU_iff {σ : L →+* L} (hσ : ∀ x, Valued.v (σ x) = Valued.v x) (g : GU σ n) (hg : IsUnipU g) :
    g ∈ PositivityTheory.SphericalProduct.IwU σ n ↔
      (((g : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)) - 1 ∈ upLat L (fun _ _ : Fin n => (0 : ℤ)) := by sorry
