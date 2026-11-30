-- Prove2me | Theorems.hex_f8.hex_8d.Thm_LateralTheory_EtaleTrace_Cov_algebraMap_field_homogeneousDegreeZero_surjective
-- name    : LateralTheory.EtaleTrace.Cov.algebraMap_field_homogeneousDegreeZero_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:31:19.583596+00:00
-- url     : https://prove2.me/theorems/f88d3057-b3a4-5127-95ab-e395586c164d
-- title:
--   Cov: algebra Map field homogeneous Degree Zero surjective
-- statement:
--   The Cov construction uses the algebra Map field homogeneous Degree Zero surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/PNBasicPf.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/PNBasicPf.lean#L12-L22

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_01.hex_57.Def_Development_EtaleCohomology_EtaleTrace_PNBasicPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov

theorem LateralTheory.EtaleTrace.Cov.algebraMap_field_homogeneousDegreeZero_surjective (k : Type) [Field k] (d : ℕ) :
    Function.Surjective (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k 0)) := by sorry
