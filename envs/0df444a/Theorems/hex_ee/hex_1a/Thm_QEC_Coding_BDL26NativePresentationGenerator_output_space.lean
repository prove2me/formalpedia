-- Prove2me | Theorems.hex_ee.hex_1a.Thm_QEC_Coding_BDL26NativePresentationGenerator_output_space
-- name    : QEC.Coding.BDL26NativePresentationGenerator.output_space
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T00:05:17.291386+00:00
-- url     : https://prove2.me/theorems/ee1a2650-4af5-47cc-880b-1e0d0002d988
-- title:
--   BDL26 Native Presentation Generator: output space
-- statement:
--   Full retained output includes all false matrix entries and both face copies.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/NativePresentationGenerator.lean#L5111-L5165
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/NativePresentationGenerator.lean#L5111-L5165

import Definitions.hex_5e.hex_a9.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_InputSize
import Definitions.hex_a2.hex_f0.Def_QEC_Coding_FiniteAlternatingConstruction_BoundedValenceSuccessors
import Definitions.hex_d4.hex_c3.Def_QEC_Coding_FiniteAlternatingConstruction_QuantitativeBounds
import Definitions.hex_45.hex_c4.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_SeedEmbedding
import Definitions.hex_34.hex_0c.Def_QEC_Coding_FiniteAlternatingConstruction_NativePresentationGenerator
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26NativePresentationGenerator
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26RXLocalReplacement hiding Two
open BDL26QuantitativeBounds BDL26BoundedValence
open BDL26RandomPerturbation

theorem QEC.Coding.BDL26NativePresentationGenerator.output_space (S : OddScale) (n : ℕ) :
    outputRecords (setupQ S n).1≤(inputRadius S n)^10 := by sorry
