-- Prove2me | Theorems.hex_e7.hex_bc.Thm_ssc_tm_stack_subcall
-- name    : ssc_tm_stack_subcall
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:19.372801+00:00
-- url     : https://prove2.me/theorems/e7bccd7e-bfdd-5ebc-bbdc-86edbb2abafc
-- title:
--   Calling a native Turing machine from a finite stack program
-- statement:
--   A computation of t transitions using S visited cells can be executed in at most 4t+7S+10 stack instructions with an explicit space bound. The caller's other stacks are preserved.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, computational ingredients of the contraction theorem and its Boolean specialization

import Definitions.hex_26.hex_6d.Def_SscNativeCall

open Ssc Ssc.StackCode Ssc.NativeStack

theorem ssc_tm_stack_subcall {k q : ℕ} (p : Ports k) (M : Machine q) (bank : Banks k)
    (word : List Symbol) (answer : List Bool→Prop) (t S : ℕ) (run : HaltsUsing M word answer t S) :
    ∃ bits, answer bits ∧ ∃ u≤4*t+7*S+10,
      Run (call p M) ((pack bank).length+8*S+10)
        (.enter,frame p bank [] (bodyBits word)) u (.done,frame p bank [] bits) := by sorry
