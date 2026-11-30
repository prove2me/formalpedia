-- Prove2me | Theorems.hex_e1.hex_c5.Thm_PvsNP_OnlineJointHybrid_joint_hybrid_capacity
-- name    : PvsNP.OnlineJointHybrid.joint_hybrid_capacity
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T11:18:59.908433+00:00
-- url     : https://prove2.me/theorems/e1c5a940-aeb3-48b1-a22c-66bf4952b848
-- title:
--   Independent replacements in an accepting one-pass run share a single code capacity
-- statement:
--   Suppose every length-N terminal accepting word has a description in a finite code type. A fixed-length diagnostic prefix identifies each anchor. At each successive time window, the anchor has a family of distinct equal-length input blocks from which the machine reaches the same prescribed work configuration. It follows that the sum over anchors of the products of the window family sizes is at most the cardinality of the code type.
-- source:
--   Exact run concatenation and finite cardinality. The fixed-region hybrid method is motivated by recent one-work-tape lower bound work.

import Definitions.hex_ee.hex_05.Def_JointInputBlockRun

set_option autoImplicit false
open PvsNP PvsNP.OnlineJointHybrid PvsNP.WorkBoundarySplice PvsNP.OnlineWindowIO

variable {Q A : Type}

theorem PvsNP.OnlineJointHybrid.joint_hybrid_capacity {M : OnlineMachine Q A} {G Code : Type}
    [Fintype G] [Fintype Code] {n : ℕ}
    (Choice : G → Fin n → Type) [∀ g i, Fintype (Choice g i)]
    (start : Config Q A) (pre : G → List Bool) (preLen : ℕ)
    (preLength : ∀ g, (pre g).length = preLen) (identifies : Function.Injective pre)
    (configs : G → Fin (n+1) → Config Q A) (preClock : G → ℕ)
    (preRun : ∀ g, BlockRun M start (pre g) (configs g 0) (preClock g))
    (blk : ∀ g i, Choice g i → List Bool)
    (blkLen : G → Fin n → ℕ)
    (fixed : ∀ g i v, (blk g i v).length = blkLen g i)
    (distinct : ∀ g i, Function.Injective (blk g i))
    (clock : ∀ g i, Choice g i → ℕ)
    (piece : ∀ g i v, BlockRun M (configs g i.castSucc) (blk g i v)
      (configs g i.succ) (clock g i v))
    (trailer : G → List Bool) (finish : G → Config Q A) (trailerClock : G → ℕ)
    (postRun : ∀ g, OnlineRun M (configs g (Fin.last n),trailer g) (finish g,[]) (trailerClock g))
    (N : ℕ) (total : ∀ g, preLen + (∑ i, blkLen g i) + (trailer g).length = N)
    (Accept : Q → Prop) (accepts : ∀ g, Accept (finish g).state)
    (halts : ∀ g, onlineStep M (finish g,[]) = none) (decode : Code → List Bool)
    (sound : ∀ w z t, w.length = N → OnlineRun M (start,w) z t → onlineStep M z = none →
      Accept z.1.state → ∃ c, decode c = w) :
    (∑ g, ∏ i, Fintype.card (Choice g i)) ≤ Fintype.card Code := by sorry
