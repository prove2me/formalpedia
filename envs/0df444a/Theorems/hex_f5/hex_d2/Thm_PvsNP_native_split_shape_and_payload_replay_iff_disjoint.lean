-- Prove2me | Theorems.hex_f5.hex_d2.Thm_PvsNP_native_split_shape_and_payload_replay_iff_disjoint
-- name    : PvsNP.native_split_shape_and_payload_replay_iff_disjoint
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T17:54:52.892494+00:00
-- url     : https://prove2.me/theorems/f5d28c7f-5106-5253-b327-fb6b0b635c34
-- title:
--   Native replay from a separate shape and payload stream detects disjointness
-- statement:
--   Each shape bit selects alternating right-left moves or two right moves followed by two left moves. Pushes write and move right. Pops move left and check the symbol. The stream used both for write values and read claims lists each payload bit followed by false. For any starting native work tape and equal-length inputs, the report is valid exactly when the two input bit words have no aligned true bits.
-- source:
--   Native tape zipper and a depth-two matching gadget.

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

theorem PvsNP.native_split_shape_and_payload_replay_iff_disjoint (u v : List Bool) (sameLength : u.length = v.length)
    (tape : Turing.MultiTapeTM.Universal.Tape) :
    let bitSymbol := fun b : Bool => if b then some (1 : ℕ) else some 0
    let shape := u.flatMap (fun nested => if nested then [true, true, false, false]
      else [true, false, true, false])
    let payload := v.flatMap (fun bit => [bit, false])
    let step := fun (s : Turing.MultiTapeTM.Universal.Tape × List Bool × List Bool) (push : Bool) =>
      if push then
        match s.2.1 with
        | [] => none
        | bit :: rest => some (s.1.apply (some (bitSymbol bit), .pos), rest, s.2.2)
      else
        match s.2.2 with
        | [] => none
        | bit :: rest =>
          let newTape := s.1.apply (none, .neg)
          if newTape.read = bitSymbol bit then some (newTape, s.2.1, rest) else none
    ((shape.foldlM step (tape, payload, payload)).isSome = true) ↔
      (true, true) ∉ u.zip v := by sorry
