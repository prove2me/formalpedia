-- Prove2me | Theorems.hex_eb.hex_47.Thm_PositivityTheory_Rg_BcB_CV_LocP_exists_diag
-- name    : PositivityTheory.Rg.BcB.CV.LocP.exists_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:31:21.33067+00:00
-- url     : https://prove2.me/theorems/eb47700c-9ae7-51f8-b516-54c65638fd34
-- title:
--   Loc P: exists diag
-- statement:
--   The Loc P construction uses the exists diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/QuotientVanishing/LocalQuotientIntegrals/IsCompactEntryBall.lean#L18-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/QuotientVanishing/LocalQuotientIntegrals/IsCompactEntryBall.lean#L18-L51

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_17.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormOneMulCompactOfTwistedNormCompact
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_df.hex_b4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DensityPointOfCornerSimple
import Definitions.hex_0e.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_IsCompactEntryBall
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_b1.hex_5a.Thm_GlobalTheory_InertThetaCompare_exists_diag
import Theorems.hex_e3.hex_1b.Thm_GlobalTheory_SplitPlace_exists_diag
import Theorems.hex_d9.hex_76.Thm_GlobalTheory_TriangularIsometryBoundedPowers_exists_diag
import Theorems.hex_00.hex_c9.Thm_GlobalTheory_WeilDeligne_Unram_exists_diag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open scoped Pointwise
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CV PositivityTheory.Rg.BcB.CV.LocP
variable {n : ℕ}

theorem PositivityTheory.Rg.BcB.CV.LocP.exists_diag (γ : Matrix (Fin n) (Fin n) ℂ) (h : γ.charpoly.Separable) :
    ∃ (P : GL (Fin n) ℂ) (lam : Fin n → ℂ), Function.Injective lam ∧
      γ = P.val * diagonal lam * (P⁻¹).val := by sorry
