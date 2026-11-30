-- Prove2me | Theorems.hex_e2.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_mul_inv_apply_eq_det_div
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.mul_inv_apply_eq_det_div
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:32:30.260797+00:00
-- url     : https://prove2.me/theorems/e24fb566-abc4-448e-8ddb-d88ea6245c33
-- title:
--   Flag Bun: mul inv apply eq det div
-- statement:
--   The Flag Bun construction uses the mul inv apply eq det div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MinorRatioRegularOfInvertible.lean#L8-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MinorRatioRegularOfInvertible.lean#L8-L26

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_83.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MinorRatioRegularOfInvertible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.mul_inv_apply_eq_det_div {K : Type} [Field K] {n r m : ℕ} (F : Matrix (Fin n) (Fin r) K)
    (J : Fin m → Fin n) (c : Fin m → Fin r) (j : Fin n) (l : Fin m) :
    ((F.submatrix id c) * (F.submatrix J c)⁻¹) j l =
      (F.submatrix (Function.update J l j) c).det / (F.submatrix J c).det := by sorry
