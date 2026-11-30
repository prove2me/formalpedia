-- Prove2me | Theorems.hex_f3.hex_42.Thm_LateralTheory_EtaleFoundations_ExactLocPf_kernel_lift_sec
-- name    : LateralTheory.EtaleFoundations.ExactLocPf.kernel_lift_sec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:29:35.015812+00:00
-- url     : https://prove2.me/theorems/f342c837-9f09-5409-bbee-2a3c74d19703
-- title:
--   Exact Loc Pf: kernel lift sec
-- statement:
--   The Exact Loc Pf construction uses the kernel lift sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExactLocPf.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExactLocPf.lean#L9-L17

import Definitions.hex_6c.hex_2f.Def_Development_EtaleCohomology_TateTwists_EtaleSheafInjectiveResolutionInitialShortComplex
import Definitions.hex_bd.hex_68.Def_Development_EtaleCohomology_TateTwists_ExactLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.ExactLocPf
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.ExactLocPf.kernel_lift_sec (S : ShortComplex (Shv R)) (U : Scheme.{0}) (b : Sec S.X₂ U)
    (hb : Sec.map S.g b = 0) : ∃ k : Sec (kernel S.g) U, Sec.map (kernel.ι S.g) k = b := by sorry
