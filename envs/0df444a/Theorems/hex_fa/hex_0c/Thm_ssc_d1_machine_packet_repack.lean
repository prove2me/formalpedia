-- Prove2me | Theorems.hex_fa.hex_0c.Thm_ssc_d1_machine_packet_repack
-- name    : ssc_d1_machine_packet_repack
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:52.235499+00:00
-- url     : https://prove2.me/theorems/fa0ca5e0-3d8d-5951-9975-c8d9cdd25fc6
-- title:
--   Converting a frozen packet entry to another precision
-- statement:
--   The word program resizes every coordinate of a stored packet's value and returns the encoded two-level array of its frozen entry at the new precision.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_ee.hex_88.Def_SscEntryEncoding
import Definitions.hex_08.hex_9d.Def_SscRecursiveNetwork

open Ssc Ssc.D1 Ssc.WordCode

theorem ssc_d1_machine_packet_repack {f : Polynomial ℤ} (mon : f.Monic) (d k p q : ℕ) (dim : f.natDegree=d+1)
    (hp : 0<p) (x : SampleBlock d k p) (tail : List Bool) (s : Store 11)
    (raw : s 0=(TapeCodec.block d k p).write x++tail) (old : (s 1).length=p) (new_ : (s 2).length=q)
    (ambient : (s 3).length=q) (count : (s 4).length=(k+1)*(d+1)) :
    let y := freezeEntry mon (k+1) p (RingCode.decodeTower f p x)
    Repack.program.proc.result s 0=tail ∧ Repack.program.proc.result s 5=(TapeCodec.block d k q).write
      (RingCode.encodeTower d k mon q (towerTransfer (residueHom q) f (k+1) y)) := by sorry
