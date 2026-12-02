-- Prove2me | Theorems.hex_eb.hex_25.Thm_Besicovitch_endpoint_radial_stationarity
-- name    : Besicovitch.endpoint_radial_stationarity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:21:03.145294+00:00
-- url     : https://prove2.me/theorems/eb2507b3-858d-5cb2-8194-acd5a57f2401
-- title:
--   Besicovitch: endpoint radial stationarity
-- statement:
--   Cramer's endpoint weights satisfy radial stationarity exactly.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointWeights.lean#L866-L873
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointWeights.lean#L866-L873

module
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_3f.hex_18.Def_Besicovitch_Certificates_RadicalInterval
public import Definitions.hex_ea.hex_93.Def_Besicovitch_SixPoint_WeightedReduction
public import Definitions.hex_e3.hex_6b.Def_Besicovitch_SixPoint_EndpointWeights
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.endpoint_radial_stationarity :
    endpointSecondDistanceDerivative cStar certifiedEndpointPair.2 +
        endpointLambda * endpointLambdaRadialCoefficient cStar +
      endpointMu * endpointMuRadialCoefficient cStar certifiedEndpointPair.2 = 0 := by sorry
