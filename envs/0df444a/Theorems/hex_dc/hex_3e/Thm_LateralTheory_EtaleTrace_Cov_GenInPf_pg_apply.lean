-- Prove2me | Theorems.hex_dc.hex_3e.Thm_LateralTheory_EtaleTrace_Cov_GenInPf_pg_apply
-- name    : LateralTheory.EtaleTrace.Cov.GenInPf.pg_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:37:35.513718+00:00
-- url     : https://prove2.me/theorems/dc3e2b50-1e70-56c8-955f-d3317cec2a55
-- title:
--   Gen In Pf: pg apply
-- statement:
--   The Gen In Pf construction uses the pg apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOfAwayPf.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOfAwayPf.lean#L15-L17

import Definitions.hex_05.hex_2d.Def_Development_EtaleCohomology_EtaleTrace_GenInPf
import Definitions.hex_31.hex_79.Def_Development_EtaleCohomology_EtaleTrace_GenOfAwayPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov LateralTheory.EtaleTrace.Cov.GenInPf
variable {k : Type} [Field k] {N : ℕ}

theorem LateralTheory.EtaleTrace.Cov.GenInPf.pg_apply {X : Scheme.{0}} [IsIntegral X] (ι : X ⟶ PN k N) (U : (PN k N).Opens)
    (hU : genericPoint X ∈ ι ⁻¹ᵁ U) (s : Γ(PN k N, U)) :
    pg ι U hU s = X.presheaf.germ _ (genericPoint X) hU (ι.app U s) := by sorry
