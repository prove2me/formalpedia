-- Prove2me | Theorems.hex_ed.hex_fa.Thm_Formalism_FourierDecayAlt_P_CutBP_block_growth_bound_of_compact_coef_of_germ_data
-- name    : Formalism.FourierDecayAlt.P.CutBP.block_growth_bound_of_compact_coef_of_germ_data
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:51:12.638792+00:00
-- url     : https://prove2.me/theorems/edfae531-9dd7-598d-942c-8a593a73f849
-- title:
--   Cut BP: block growth bound of compact coef of germ data
-- statement:
--   The Cut BP construction uses the block growth bound of compact coef of germ data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermFin.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermFin.lean#L15-L20

import Definitions.hex_7f.hex_b5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermMean
import Definitions.hex_f1.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermContinuityAllLevels
import Definitions.hex_41.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermFin
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt

theorem Formalism.FourierDecayAlt.P.CutBP.block_growth_bound_of_compact_coef_of_germ_data (hA : P5.ThmPActual) {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}
    (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) (G : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Y : Finset ℝ) (K N : ℕ) (Cb : ℝ)
    (hCb : KB.InDDplus2 P p.l0 p.T.base Cb p.Θ) (hG : KB.CptCoef p.T.base G) (hnn : ∀ y, 0 < nn y)
    (hL : GermDataLowAll) (hT : GermDataTopAll) : TBB.BlockGrowthBound p nn G Y K N := by sorry
