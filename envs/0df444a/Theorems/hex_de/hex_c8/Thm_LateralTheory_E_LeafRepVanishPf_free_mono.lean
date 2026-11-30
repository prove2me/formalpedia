-- Prove2me | Theorems.hex_de.hex_c8.Thm_LateralTheory_E_LeafRepVanishPf_free_mono
-- name    : LateralTheory.E.LeafRepVanishPf.free_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:52:58.771199+00:00
-- url     : https://prove2.me/theorems/dec83d35-5e40-4a1c-8ad4-2222ab109f69
-- title:
--   Leaf Rep Vanish Pf: free mono
-- statement:
--   The Leaf Rep Vanish Pf construction uses the free mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRepVanishPf.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRepVanishPf.lean#L10-L21

import Definitions.hex_88.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_LeafSupport
import Definitions.hex_51.hex_02.Def_Development_EtaleCohomology_EtaleSheaves_LeafRepVanishPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafRepVanishPf
variable (R : Type) [CommRing R]

theorem LateralTheory.E.LeafRepVanishPf.free_mono {P Q : PSh} (φ : P ⟶ Q) [Mono φ] : Mono ((free R).map φ) := by sorry
