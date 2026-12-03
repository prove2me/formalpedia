-- Prove2me | Theorems.hex_fd.hex_f2.Thm_LateralTheory_EtaleTrace_Cov_FinSurj_of_full
-- name    : LateralTheory.EtaleTrace.Cov.FinSurj_of_full
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:45:31.38877+00:00
-- url     : https://prove2.me/theorems/fdf27236-9953-5076-ae37-b79ad42f9d7e
-- title:
--   Cov: Fin Surj of full
-- statement:
--   The Cov construction uses the Fin Surj of full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FinSurjPfAll.lean#L87-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FinSurjPfAll.lean#L87-L87

import Definitions.hex_93.hex_72.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPfDense
import Definitions.hex_04.hex_62.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPfAll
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

theorem LateralTheory.EtaleTrace.Cov.FinSurj_of_full (h1 : PNBasic) : FinSurj := by sorry
