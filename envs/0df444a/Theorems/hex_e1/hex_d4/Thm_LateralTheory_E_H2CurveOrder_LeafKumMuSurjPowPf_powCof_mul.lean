-- Prove2me | Theorems.hex_e1.hex_d4.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPowPf_powCof_mul
-- name    : LateralTheory.E.H2CurveOrder.LeafKumMuSurjPowPf.powCof_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:56:23.921985+00:00
-- url     : https://prove2.me/theorems/e1d4d6e7-0c99-4c13-93a6-efb7385741a6
-- title:
--   Leaf Kum Mu Surj Pow Pf: pow Cof mul
-- statement:
--   The Leaf Kum Mu Surj Pow Pf construction uses the pow Cof mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPowPf.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPowPf.lean#L10-L11

import Definitions.hex_3c.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPf
import Definitions.hex_83.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPowPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuSurjPowPf

theorem LateralTheory.E.H2CurveOrder.LeafKumMuSurjPowPf.powCof_mul {A : Type*} [CommRing A] (u v : A) (q : ℕ) : powCof u v q * (u - v) = u ^ q - v ^ q := by sorry
