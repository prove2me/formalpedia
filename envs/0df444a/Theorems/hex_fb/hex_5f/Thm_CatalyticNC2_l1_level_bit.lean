-- Prove2me | Theorems.hex_fb.hex_5f.Thm_CatalyticNC2_l1_level_bit
-- name    : CatalyticNC2.l1_level_bit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T10:24:02.163936+00:00
-- url     : https://prove2.me/theorems/fb5f088a-dba0-53bd-9b8d-07f069be298a
-- title:
--   A register program computing one bit of a level operator
-- statement:
--   This is the contract of the program fragment that computes one entry of the level-$j$ operator of one gate, reading the bank below and the buffer from the catalytic tape.
--
--   The register language is the one used by the platform's catalytic matching development, with $512$ registers holding numbers below $2^w$. "Standing conditions" are those of the core program: registers $0$ to $3$ hold $n+2$, $b$, $L$ and the prefix length, the heads are in range, the catalytic head is within the layout and the tape is long enough.
--
--   There are a program and constants $c,k$ such that the following holds for a valid instance, slab depth $b\ge1$ and $L$ slabs. Let $1\le s\le L$, $1\le j\le b+1$, let $g$ be a gate, $X$ a set of the family $F_j$ and $\sigma$ cut states. Suppose the standing conditions hold and the registers contain $s$, $j$, $g$, the code of $X$, the code of the states of $\sigma$ at the end cuts of $X$, and a mode bit. Then the program terminates within $((L+1)\,n\,2^b)^k$ steps with one register holding the bit
--
--   $$A^{(j)}(Y,v)_X(\sigma),$$
--
--   the component at $X$ and $\sigma$ of the level-$j$ operator of the matrix word of $g$ for the concrete cyclic orders, where $Y$ is the family of masks of gate $g$ in the bank of slab $s$ at level $j-1$ stored on the tape, and $v$ is the vector of gate bits of the buffer of slab $s$ stored on the tape (mode $1$) or the zero vector (mode $0$). The catalytic tape, the output and all registers numbered below $96$ other than the result register are unchanged, and the standing conditions hold again.
--
--   At level $1$ the bit is a single matrix entry; at higher levels it is the pivot operator, a sum over pivots and over states at junction cuts of products of two mask bits and one matrix entry.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 7, Section 4, paragraph "Evaluating an affine function in one source call" (computing $A_X(Y,\cdot)$ for readable masks)

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_ca.hex_02.Def_CatalyticNC2_Algorithm
import Definitions.hex_b5.hex_5d.Def_CatalyticNC2_Trace
import Definitions.hex_55.hex_a5.Def_CatalyticNC2_Layout
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_d9.hex_f3.Def_CatalyticNC2_PrimSpec
import Definitions.hex_4c.hex_a4.Def_CatalyticNC2_OrderC
import Definitions.hex_c3.hex_68.Def_CatalyticNC2_OrderAlg

namespace CatalyticNC2

theorem l1_level_bit :
    ∃ (P : CatalyticMatching.Impl.Prog CatalyticMatching.Impl.NR) (c k : ℕ),
      ∀ (pre : List Bool) (I : Instance), I.Valid →
        ∀ (b L w : ℕ), 1 ≤ b →
          ∀ (sl j g : ℕ) (mode : Bool) (X : Finset (Fin (2 ^ (b + 1) - 1)))
            (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) (hg : g < I.gates.length),
            1 ≤ sl → sl ≤ L → 1 ≤ j → j ≤ b + 1 → InLevel j X →
            ∀ s : CatalyticMatching.Impl.St CatalyticMatching.Impl.NR,
              CoreState pre I b L w c s →
              s.reg (CatalyticMatching.Impl.rg 4) = sl →
              s.reg (CatalyticMatching.Impl.rg 5) = j →
              s.reg (CatalyticMatching.Impl.rg 64) = g →
              s.reg (CatalyticMatching.Impl.rg 65) = Nat.ofDigits (2 ^ (b + 1)) (endCuts X) →
              s.reg (CatalyticMatching.Impl.rg 66) =
                Nat.ofDigits (2 ^ b) ((endCuts X).map fun c =>
                  stateNum b (σ ⟨min c (2 ^ (b + 1) - 1), by omega⟩)) →
              s.reg (CatalyticMatching.Impl.rg 67) = (if mode then 1 else 0) →
              CatalyticMatching.Impl.Terminates (pre ++ I.encode) w P s
                (fun s' =>
                  s'.reg (CatalyticMatching.Impl.rg 68) =
                    (if levelOp (wordMatrix I.gates I.input b g) (ordAlg b) j
                        (((memOf (Layout.mk I.gates.length b L) s.cat).bank sl (j - 1)).2 ⟨g, hg⟩)
                        (if mode then ((memOf (Layout.mk I.gates.length b L) s.cat).buf sl).1
                          else 0) X σ = 1 then 1 else 0) ∧
                  (∀ r : CatalyticMatching.Impl.Reg, r.val < 96 → r.val ≠ 68 →
                    s'.reg r = s.reg r) ∧
                  s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w c s')
                (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ k) := by sorry

end CatalyticNC2
