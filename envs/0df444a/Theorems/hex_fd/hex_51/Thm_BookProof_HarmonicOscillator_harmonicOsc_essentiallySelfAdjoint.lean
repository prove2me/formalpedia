-- Prove2me | Theorems.hex_fd.hex_51.Thm_BookProof_HarmonicOscillator_harmonicOsc_essentiallySelfAdjoint
-- name    : BookProof.HarmonicOscillator.harmonicOsc_essentiallySelfAdjoint
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T11:59:24.595835+00:00
-- url     : https://prove2.me/theorems/fd51de6a-c9f4-4146-bd77-110fda488d29
-- title:
--   `BookProof.HarmonicOscillator.harmonicOsc_essentiallySelfAdjoint` : EssentiallySelfAdjointOn hermiteCore harmonicOscOp
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHarmonicOscillatorEsa`.
--
--   `BookProof.HarmonicOscillator.harmonicOsc_essentiallySelfAdjoint` : EssentiallySelfAdjointOn hermiteCore harmonicOscOp
--
--   Formalization note: Lean 4 identifier `BookProof.HarmonicOscillator.harmonicOsc_essentiallySelfAdjoint`.

-- Generated from ChapterHarmonicOscillatorEsa.lean — theorem BookProof.HarmonicOscillator.harmonicOsc_essentiallySelfAdjoint
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_4b.hex_42.Def_ChapterStrichartzHermiteQG
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_a9.hex_d3.Def_ChapterHarmonicOscillatorEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
open BookProof.HarmonicOscillator



open MeasureTheory Polynomial BookProof.HermiteCore BookProof.HermiteStrichartzQG
open BookProof.FarisLavine

theorem BookProof.HarmonicOscillator.harmonicOsc_essentiallySelfAdjoint :
    EssentiallySelfAdjointOn hermiteCore harmonicOscOp := by sorry
