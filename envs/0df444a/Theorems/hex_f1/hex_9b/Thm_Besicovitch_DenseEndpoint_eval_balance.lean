-- Prove2me | Theorems.hex_f1.hex_9b.Thm_Besicovitch_DenseEndpoint_eval_balance
-- name    : Besicovitch.DenseEndpoint.eval_balance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:01:50.316964+00:00
-- url     : https://prove2.me/theorems/f19b7537-3954-51cc-83c1-78a9140a2085
-- title:
--   Dense Endpoint: eval balance
-- statement:
--   The Dense Endpoint construction uses the eval balance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointIsolation.lean#L168-L176
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointIsolation.lean#L168-L176

module
public import Definitions.hex_a6.hex_cf.Def_Besicovitch_Certificates_Krawczyk
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Function NNReal Set
open Besicovitch

theorem Besicovitch.DenseEndpoint.eval_balance (u : EndpointCertificateSpace) :
    DenseBivariatePolynomial.eval DenseEndpoint.balance (u 0) (u 1) =
      endpointBalanceCleared (endpointCertificateS u) (endpointCertificateB u) := by sorry
