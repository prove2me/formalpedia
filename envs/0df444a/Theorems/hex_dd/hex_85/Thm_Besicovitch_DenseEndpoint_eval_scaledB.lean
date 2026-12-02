-- Prove2me | Theorems.hex_dd.hex_85.Thm_Besicovitch_DenseEndpoint_eval_scaledB
-- name    : Besicovitch.DenseEndpoint.eval_scaledB
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:02:08.165759+00:00
-- url     : https://prove2.me/theorems/dd85c875-44c8-5bfa-8445-eddb6fbb6485
-- title:
--   Dense Endpoint: eval scaled B
-- statement:
--   The Dense Endpoint construction uses the eval scaled B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointIsolation.lean#L161-L166
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointIsolation.lean#L161-L166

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

theorem Besicovitch.DenseEndpoint.eval_scaledB (u : EndpointCertificateSpace) :
    DenseBivariatePolynomial.eval DenseEndpoint.scaledB (u 0) (u 1) =
      endpointCertificateB u := by sorry
