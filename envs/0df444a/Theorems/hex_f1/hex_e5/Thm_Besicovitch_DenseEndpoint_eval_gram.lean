-- Prove2me | Theorems.hex_f1.hex_e5.Thm_Besicovitch_DenseEndpoint_eval_gram
-- name    : Besicovitch.DenseEndpoint.eval_gram
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:02:08.06203+00:00
-- url     : https://prove2.me/theorems/f1e555fa-bc4a-5069-b6d1-dcbeb4dff1c5
-- title:
--   Dense Endpoint: eval gram
-- statement:
--   The Dense Endpoint construction uses the eval gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointIsolation.lean#L178-L186
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointIsolation.lean#L178-L186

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

theorem Besicovitch.DenseEndpoint.eval_gram (u : EndpointCertificateSpace) :
    DenseBivariatePolynomial.eval DenseEndpoint.gram (u 0) (u 1) =
      endpointGramCleared (endpointCertificateS u) (endpointCertificateB u) := by sorry
