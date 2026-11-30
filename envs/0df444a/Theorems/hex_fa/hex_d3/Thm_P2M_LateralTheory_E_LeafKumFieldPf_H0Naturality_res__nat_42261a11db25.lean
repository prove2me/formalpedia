-- Prove2me | Theorems.hex_fa.hex_d3.Thm_P2M_LateralTheory_E_LeafKumFieldPf_H0Naturality_res__nat_42261a11db25
-- name    : P2M_LateralTheory_E_LeafKumFieldPf_H0Naturality_res__nat_42261a11db25
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:14:00.85982+00:00
-- url     : https://prove2.me/theorems/fad3d49c-066c-5512-ac52-6934b464ef1d
-- title:
--   P2 M Lateral Theory E Leaf Kum Field Pf H0 Naturality res  nat 42261a11db25: P2 M Lateral Theory E Leaf Kum Field Pf H0 Naturality res  nat 42261a11db25
-- statement:
--   The P2 M Lateral Theory E Leaf Kum Field Pf H0 Naturality res  nat 42261a11db25 construction uses the P2 M Lateral Theory E Leaf Kum Field Pf H0 Naturality res  nat 42261a11db25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerFields/H0Naturality.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerFields/H0Naturality.lean#L10-L18

import Definitions.hex_19.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_KummerH0Surjection
import Definitions.hex_6a.hex_1f.Def_Development_EtaleCohomology_EtaleSheaves_KummerFields_H0Naturality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.KummerH0Surjection
open CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafKumFieldPf LateralTheory.E.LeafKumFieldPf.H0Naturality
set_option backward.isDefEq.respectTransparency false

theorem P2M_LateralTheory_E_LeafKumFieldPf_H0Naturality_res__nat_42261a11db25 {F G : Shv ℤ} (φ : F ⟶ G) : resι ℤ F ≫ (resMap ℤ φ).f 0 = φ ≫ resι ℤ G := by sorry

alias «LateralTheory».«E».«LeafKumFieldPf».«H0Naturality».«resι_nat» := P2M_LateralTheory_E_LeafKumFieldPf_H0Naturality_res__nat_42261a11db25
