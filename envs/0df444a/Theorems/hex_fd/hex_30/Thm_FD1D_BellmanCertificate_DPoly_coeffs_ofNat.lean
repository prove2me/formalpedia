-- Prove2me | Theorems.hex_fd.hex_30.Thm_FD1D_BellmanCertificate_DPoly_coeffs_ofNat
-- name    : FD1D.BellmanCertificate.DPoly.coeffs_ofNat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:44:41.304446+00:00
-- url     : https://prove2.me/theorems/fd30fe35-2377-4c32-93de-b0e85c262322
-- title:
--   DPoly: coeffs of Nat
-- statement:
--   The DPoly construction uses the coeffs of Nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L66-L68
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L66-L68

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly

theorem FD1D.BellmanCertificate.DPoly.coeffs_ofNat (n : ℕ) [OfNat R (n + 2)] :
    (OfNat.ofNat (n + 2) : DPoly R).coeffs =
      [OfNat.ofNat (n + 2)] := by sorry

attribute [defeq] FD1D.BellmanCertificate.DPoly.coeffs_ofNat
