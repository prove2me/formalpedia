-- Prove2me | Theorems.hex_de.hex_82.Thm_RSGRecognition_framedVerifierInput_polytime
-- name    : RSGRecognition.framedVerifierInput_polytime
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-29T19:15:24.246133+00:00
-- url     : https://prove2.me/theorems/de8286be-558d-5f7f-90a3-20330a6dde64
-- title:
--   Polynomial-time framing of a verifier input and certificate
-- statement:
--   Encode an input word and a witness word over the disjoint union of two copies of the binary alphabet. A symbol in the first copy belongs to the input, and a symbol in the second belongs to the witness. There is a deterministic polynomial-time stack Turing machine that outputs the unary input length, a zero delimiter, the input word, and the witness word, in that order. This is the input format used by the NP verifiers for Riemannian symmetric graph recognition.
-- source:
--   Auxiliary lemma for Sirawit Pongnakintr, Riemannian Symmetric Graphs, v2, §4, https://hexagonmath.org/2611.01261v2

import Definitions.hex_7d.hex_98.Def_rsg_recognition_core

theorem RSGRecognition.framedVerifierInput_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (Computability.encodingProd
        (Computability.encodingList Bool) (Computability.encodingList Bool)).encode
      RSGRecognition.wordEncoding.encode
      (fun pair : RSGRecognition.Word × RSGRecognition.Word =>
        RSGRecognition.frame pair.1 ++ pair.2)) := by sorry
