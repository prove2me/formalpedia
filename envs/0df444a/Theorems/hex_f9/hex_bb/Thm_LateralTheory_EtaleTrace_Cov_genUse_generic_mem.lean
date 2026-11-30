-- Prove2me | Theorems.hex_f9.hex_bb.Thm_LateralTheory_EtaleTrace_Cov_genUse_generic_mem
-- name    : LateralTheory.EtaleTrace.Cov.genUse_generic_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:30:43.129026+00:00
-- url     : https://prove2.me/theorems/f9bb553b-f334-59c8-ae6d-908e846ca381
-- title:
--   Cov: gen Use generic mem
-- statement:
--   The Cov construction uses the gen Use generic mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenUsePf.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenUsePf.lean#L9-L10

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_c8.hex_0d.Def_Development_EtaleCohomology_EtaleTrace_GenUsePf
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

theorem LateralTheory.EtaleTrace.Cov.genUse_generic_mem {X : Scheme.{0}} [IsIntegral X] (U : X.Opens) (x : X) (hx : x ∈ U) : genericPoint X ∈ U := by sorry
