-- Prove2me | Theorems.hex_fd.hex_57.Thm_ssc_d1_machine_original_repack
-- name    : ssc_d1_machine_original_repack
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:50.733974+00:00
-- url     : https://prove2.me/theorems/fd572f51-6f5e-5dbd-9a89-c25b5e736968
-- title:
--   Converting an original entry to its recursive precision
-- statement:
--   The stream program maps the base-ring coefficient record of an original entry to its complete encoded array at the precision of a recursive call.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_ee.hex_88.Def_SscEntryEncoding
import Definitions.hex_08.hex_9d.Def_SscRecursiveNetwork

open Ssc Ssc.D1 Ssc.WordCode

theorem ssc_d1_machine_original_repack {f : Polynomial ℤ} (mon : f.Monic) (d k p q : ℕ)
    (degree : f.natDegree=d+1) (hp : 0<p) (P : Polynomial (ZMod (2^p))) (rest : List Bool) (s : Store 11)
    (raw : s 0=(List.finRange (k+1)).flatMap (fun j=>(TapeCodec.residue p).write (P.coeff j.val))++rest)
    (old : (s 1).length=p) (new_ : (s 2).length=q) (ambient : (s 3).length=(d+1)*q)
    (count : (s 4).length=k+1) :
    let value := freezeEntry mon (k+1) p (intoTower (integralModulus f (ZMod (2^p))) (k+1) P)
    Repack.program.proc.result s 0=rest ∧ Repack.program.proc.result s 5=
      (TapeCodec.block d k q).write (RingCode.encodeTower d k mon q (towerTransfer (residueHom q) f (k+1) value)) := by sorry
