-- Prove2me | Theorems.hex_e4.hex_db.Thm_LateralTheory_E_StdCoverPf_mono_spMap
-- name    : LateralTheory.E.StdCoverPf.mono_spMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:05.703135+00:00
-- url     : https://prove2.me/theorems/e4db0561-06d0-5139-acd3-ab70df0062bf
-- title:
--   Std Cover Pf: mono sp Map
-- statement:
--   The Std Cover Pf construction uses the mono sp Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StdCoverPf.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StdCoverPf.lean#L8-L12

import Definitions.hex_08.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_PullInjOfIso
import Definitions.hex_6e.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_StdCoverPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.StdCoverPf

theorem LateralTheory.E.StdCoverPf.mono_spMap {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    [Mono (Spec.map (CommRingCat.ofHom φ))] : Mono (spMap φ) := by sorry
