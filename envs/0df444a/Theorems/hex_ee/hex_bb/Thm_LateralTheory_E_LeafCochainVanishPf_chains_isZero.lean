-- Prove2me | Theorems.hex_ee.hex_bb.Thm_LateralTheory_E_LeafCochainVanishPf_chains_isZero
-- name    : LateralTheory.E.LeafCochainVanishPf.chains_isZero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:54:00.495613+00:00
-- url     : https://prove2.me/theorems/eebbca33-be6e-57c2-9d63-1a763383aee9
-- title:
--   Leaf Cochain Vanish Pf: chains is Zero
-- statement:
--   The Leaf Cochain Vanish Pf construction uses the chains is Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCochainVanishPf.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCochainVanishPf.lean#L21-L24

import Definitions.hex_88.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_LeafSupport
import Definitions.hex_7e.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_FirstChernNaturality
import Definitions.hex_9f.hex_b9.Def_Development_EtaleCohomology_EtaleSheaves_LeafCochainVanishPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafCochainVanishPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.LeafCochainVanishPf.chains_isZero (E : Spc) (p : ℤ) (hp : 0 < p) : Limits.IsZero (((chains R).obj E).X p) := by sorry
