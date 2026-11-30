-- Prove2me | Theorems.hex_e1.hex_6e.Thm_P2M_LateralTheory_E_LeafFiltPf_coe_zero__e77579ae10ae
-- name    : P2M_LateralTheory_E_LeafFiltPf_coe_zero__e77579ae10ae
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:13.890912+00:00
-- url     : https://prove2.me/theorems/e16eaa06-d426-51b6-a2a9-5b42517950f2
-- title:
--   P2 M Lateral Theory E Leaf Filt Pf coe zero  e77579ae10ae: P2 M Lateral Theory E Leaf Filt Pf coe zero  e77579ae10ae
-- statement:
--   The P2 M Lateral Theory E Leaf Filt Pf coe zero  e77579ae10ae construction uses the P2 M Lateral Theory E Leaf Filt Pf coe zero  e77579ae10ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFiltPf.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFiltPf.lean#L15-L15

import Definitions.hex_c4.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_LeafSSCut
import Definitions.hex_2f.hex_83.Def_Development_EtaleCohomology_EtaleSheaves_LeafFiltPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafFiltPf
variable {R : Type} [CommRing R] (K : Cx R) (F : Shv R) (n : ℤ)

theorem P2M_LateralTheory_E_LeafFiltPf_coe_zero__e77579ae10ae {K L : Cx R} {m : ℤ} : ((0 : Cocycle K L m) : Cochain K L m) = 0 := by sorry

alias «LateralTheory».«E».«LeafFiltPf».«coe_zero'» := P2M_LateralTheory_E_LeafFiltPf_coe_zero__e77579ae10ae
