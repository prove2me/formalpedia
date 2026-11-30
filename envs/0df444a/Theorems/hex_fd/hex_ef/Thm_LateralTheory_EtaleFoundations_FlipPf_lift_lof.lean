-- Prove2me | Theorems.hex_fd.hex_ef.Thm_LateralTheory_EtaleFoundations_FlipPf_lift_lof
-- name    : LateralTheory.EtaleFoundations.FlipPf.lift_lof
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:22:05.69816+00:00
-- url     : https://prove2.me/theorems/fdef6fd7-ad3f-5760-b97c-47be64e644ad
-- title:
--   Flip Pf: lift lof
-- statement:
--   The Flip Pf construction uses the lift lof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/IsTensorFlip.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/IsTensorFlip.lean#L57-L64

import Definitions.hex_db.hex_67.Def_Development_EtaleCohomology_TateTwists_EtaleComplexPairingFlipExists
import Definitions.hex_4e.hex_33.Def_Development_EtaleCohomology_TateTwists_IsTensorFlip
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.FlipPf
open GlobalTheory.EtC
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.FlipPf.lift_lof {I J K : Cx R} (μ : Pair I J K) (U : Scheme.{0}) (w : ℤ) (p : {p : ℤ × ℤ // p.1 + p.2 = w})
    (a : Sec (I.X p.1.1) U) (b : Sec (J.X p.1.2) U) :
    μ.lift U w (DirectSum.lof (ULift.{1} R) _
      (fun q : {q : ℤ × ℤ // q.1 + q.2 = w} => Sec (I.X q.1.1) U ⊗[ULift.{1} R] Sec (J.X q.1.2) U) p (a ⊗ₜ b)) =
    μ.mul U p.1.1 p.1.2 w p.2 a b := by sorry
