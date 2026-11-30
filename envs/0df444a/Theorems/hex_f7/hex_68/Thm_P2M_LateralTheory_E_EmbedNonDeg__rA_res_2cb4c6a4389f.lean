-- Prove2me | Theorems.hex_f7.hex_68.Thm_P2M_LateralTheory_E_EmbedNonDeg__rA_res_2cb4c6a4389f
-- name    : P2M_LateralTheory_E_EmbedNonDeg__rA_res_2cb4c6a4389f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:32:15.192426+00:00
-- url     : https://prove2.me/theorems/f7687942-0b23-4b17-b6d6-d42556ac226d
-- title:
--   P2 M Lateral Theory E Embed Non Deg  r A res 2cb4c6a4389f: P2 M Lateral Theory E Embed Non Deg  r A res 2cb4c6a4389f
-- statement:
--   The P2 M Lateral Theory E Embed Non Deg  r A res 2cb4c6a4389f construction uses the P2 M Lateral Theory E Embed Non Deg  r A res 2cb4c6a4389f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EmbedNonDegOf.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EmbedNonDegOf.lean#L14-L18

import Definitions.hex_fe.hex_c4.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDeg
import Definitions.hex_2d.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDegOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.StandardEtaleChartsIdempotentGluing LateralTheory.E.ChartsGeom_vpaPf
  LateralTheory.E.GeometricData
open LateralTheory LateralTheory.E LateralTheory.E.EmbedNonDeg₂

theorem P2M_LateralTheory_E_EmbedNonDeg__rA_res_2cb4c6a4389f {A : Type} [CommRing A] {Z : Scheme.{0}} (p : Z ⟶ Spec (CommRingCat.of A)) {W X : Z.Opens}
    (h : W ≤ X) (a : A) : Z.presheaf.map (homOfLE h).op (rA p X a) = rA p W a := by sorry

alias «LateralTheory».«E».«EmbedNonDeg₂».«rA_res» := P2M_LateralTheory_E_EmbedNonDeg__rA_res_2cb4c6a4389f
