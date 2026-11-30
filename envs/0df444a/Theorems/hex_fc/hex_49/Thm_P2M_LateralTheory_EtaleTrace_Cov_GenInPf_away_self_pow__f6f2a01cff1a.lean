-- Prove2me | Theorems.hex_fc.hex_49.Thm_P2M_LateralTheory_EtaleTrace_Cov_GenInPf_away_self_pow__f6f2a01cff1a
-- name    : P2M_LateralTheory_EtaleTrace_Cov_GenInPf_away_self_pow__f6f2a01cff1a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:41:33.347337+00:00
-- url     : https://prove2.me/theorems/fc4909ba-a418-47ce-93d7-c4b31748d16c
-- title:
--   P2 M Lateral Theory Etale Trace Cov Gen In Pf away self pow  f6f2a01cff1a: P2 M Lateral Theory Etale Trace Cov Gen In Pf away self pow  f6f2a01cff1a
-- statement:
--   The P2 M Lateral Theory Etale Trace Cov Gen In Pf away self pow  f6f2a01cff1a construction uses the P2 M Lateral Theory Etale Trace Cov Gen In Pf away self pow  f6f2a01cff1a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOfAwayPf.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOfAwayPf.lean#L51-L53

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

theorem P2M_LateralTheory_EtaleTrace_Cov_GenInPf_away_self_pow__f6f2a01cff1a (x : MvPolynomial (Fin (N + 1)) k) (hx : x ∈ A k N 1) {m n : ℕ} (hmn : m = n)
    (h : x ^ n ∈ A k N (m • 1)) : Away.mk (A k N) hx m (x ^ n) h = 1 := by sorry

alias «LateralTheory».«EtaleTrace».«Cov».«GenInPf».«away_self_pow'» := P2M_LateralTheory_EtaleTrace_Cov_GenInPf_away_self_pow__f6f2a01cff1a
