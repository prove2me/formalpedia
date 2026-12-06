-- Prove2me | Theorems.hex_fa.hex_43.Thm_ssc_d1_machine_packet_choice
-- name    : ssc_d1_machine_packet_choice
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:09:11.411584+00:00
-- url     : https://prove2.me/theorems/fa43b0a9-83f6-5990-84d9-1e9a6afad1db
-- title:
--   Accumulate one packet choice
-- statement:
--   A single execution preserves the persistent header and adds precisely the compatible signed product.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_93.hex_7d.Def_SscPacketCallback

open Ssc Ssc.D1 Ssc.WordCode Ssc.D1.WordRing Ssc.D1.WordPlan Ssc.D1.CoefficientProgram
open Ssc.D1.PacketTerm Ssc.D1.PacketCallback

theorem ssc_d1_machine_packet_choice {v w m : ℕ} {A R : Type} [CommRing R] (K : Kernel v)
    (params : Store v) (ops : RingCode A) (codec : TapeCodec A) (one : A)
    (valid : Implements K params ops codec.write) (fixed : ∀ z,(codec.write z).length=w)
    (read : A→R) (alg : ops.Correct read) (unit : read one=1) (inj : Function.Injective read)
    (bits rest word : List Bool) (rows : List (PacketRow A m)) (target : Fin m→ℕ) (dw : ℕ) (sum : A) (s : Store (Scope v))
    (frame : Frame (w:=w) (m:=m) K params ops codec one bits (s ∘ bank v))
    (src : s (fixedPort v 0)=rows.flatMap (TapeCodec.row codec m).write++rest)
    (targets : s (fixedPort v 1)=TargetDebit.encoding (List.ofFn target))
    (count : (s (fixedPort v 2)).length=rows.length) (counter : s (fixedPort v 3)=word)
    (len : word.length=rows.length*dw) (width : (s (bank v (aux v 1))).length=dw)
    (cap : (s (bank v (aux v 4))).length=m+1) (initial : s (bank v (aux v 18))=codec.write sum) :
    let t := (PacketCallback.body K).proc.result s
    ∃ out : A, Frame (w:=w) (m:=m) K params ops codec one bits (t ∘ bank v) ∧ t (bank v (pub v 0))=rest ∧
      t (bank v (aux v 18))=codec.write out ∧ read out=read sum+
        ChunkChoice.contribution (rows.map (PacketSweep.readPair ops one bits read)) dw word target := by sorry
