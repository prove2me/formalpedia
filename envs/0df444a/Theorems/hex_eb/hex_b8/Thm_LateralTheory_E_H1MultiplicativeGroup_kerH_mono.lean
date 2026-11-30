-- Prove2me | Theorems.hex_eb.hex_b8.Thm_LateralTheory_E_H1MultiplicativeGroup_kerH_mono
-- name    : LateralTheory.E.H1MultiplicativeGroup.kerH_mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:30:45.129039+00:00
-- url     : https://prove2.me/theorems/ebb8976c-1f95-532a-aabe-f59e942d177e
-- title:
--   H1 Multiplicative Group: ker H mono
-- statement:
--   The H1 Multiplicative Group construction uses the ker H mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H1MultiplicativeGroup.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H1MultiplicativeGroup.lean#L35-L41

import Definitions.hex_ee.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumCut
import Definitions.hex_ca.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_H1MultiplicativeGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.H1MultiplicativeGroup
attribute [instance] Cov.cr Cov.alg Cov.et Cov.ff

theorem LateralTheory.E.H1MultiplicativeGroup.kerH_mono (A : Type) [CommRing A] (U V : Cov A) (g : U.B →ₐ[A] V.B) : kerH A U ≤ kerH A V := by sorry
