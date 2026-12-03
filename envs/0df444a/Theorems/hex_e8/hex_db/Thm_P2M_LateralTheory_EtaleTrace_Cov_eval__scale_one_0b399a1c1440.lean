-- Prove2me | Theorems.hex_e8.hex_db.Thm_P2M_LateralTheory_EtaleTrace_Cov_eval__scale_one_0b399a1c1440
-- name    : P2M_LateralTheory_EtaleTrace_Cov_eval__scale_one_0b399a1c1440
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:45:27.685717+00:00
-- url     : https://prove2.me/theorems/e8db13b5-ab69-5360-93e9-644346c2cc51
-- title:
--   P2 M Lateral Theory Etale Trace Cov eval  scale one 0b399a1c1440: P2 M Lateral Theory Etale Trace Cov eval  scale one 0b399a1c1440
-- statement:
--   The P2 M Lateral Theory Etale Trace Cov eval  scale one 0b399a1c1440 construction uses the P2 M Lateral Theory Etale Trace Cov eval  scale one 0b399a1c1440 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FinSurjPfAll.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FinSurjPfAll.lean#L9-L17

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

theorem P2M_LateralTheory_EtaleTrace_Cov_eval__scale_one_0b399a1c1440 {k K : Type} [Field k] [Field K] {n : ℕ} (f : k →+* K) (u : Fin n → K) (t : K)
    (g : MvPolynomial (Fin n) k) (hg : g.IsHomogeneous 1) :
    eval₂ f (fun j => u j * t) g = eval₂ f u g * t := by sorry

alias «LateralTheory».«EtaleTrace».«Cov».«eval₂_scale_one» := P2M_LateralTheory_EtaleTrace_Cov_eval__scale_one_0b399a1c1440
