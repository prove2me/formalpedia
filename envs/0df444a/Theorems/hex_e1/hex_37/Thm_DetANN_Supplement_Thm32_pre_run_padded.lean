-- Prove2me | Theorems.hex_e1.hex_37.Thm_DetANN_Supplement_Thm32_pre_run_padded
-- name    : DetANN.Supplement.Thm32.pre_run_padded
-- status  : Proved
-- author  : @milia
-- created : 2026-11-28T10:08:31.120312+00:00
-- url     : https://prove2.me/theorems/e13779b5-9b1f-4dc2-af2f-a2f9070ac883
-- title:
--   Theorem 3.2 construction program: one run on any padded instance
-- statement:
--   For every rational $q$, every $k$, every injective $P:[n]\to\mathbb R^{2^k}$ and every $\tau>0$, the construction program $\mathrm{pre}(q,0)$ of Theorem 3.2 (definition `DetANN_Supplement_PreProg`), started on the input layout of $P$ with parameter $\tau$, halts after some $t\le\mathrm{preT}$ steps with work $t$, where $m$ is the least natural number with $q\,p_0\le2^m\tau^2$ ($p_0=\mathrm{momentOrder}$ of the deduplicated difference set). Integer cell $0$ holds $2^m$, cell $1$ holds $2^k$, and the signs at the `SignsAt` layout are the greedy signs of the `lemma62Expr` potential.
--
--   This is milestone 21's run lemma without the hypothesis $2^k\le n$, which fails in Theorem 1.1 when $d$ is padded to $d'=2^k$.
-- source:
--   Original, written for the mission 'Deterministic Approximate Nearest Neighbors in High Dimensions' for the machine part of DetANN.theorem_1_1 (Feng, Indyk, STOC 2027 submission, Theorem 1.1, p.2; the construction of §7.4, p.19). The machine is PNormReg (definition PNormReg_Machine) with the conventions of DetANN_DataStructure.

import Mathlib
import Definitions.hex_e8.hex_39.Def_DetANN_Thm11_PreAux
import Definitions.hex_91.hex_af.Def_DetANN_Thm11_OuterProg
import Definitions.hex_e9.hex_ff.Def_DetANN_HPIMBSP
import Definitions.hex_5e.hex_d0.Def_PNormReg_Machine
import Definitions.hex_35.hex_c6.Def_PNormRegLib_Exec
import Definitions.hex_6d.hex_cd.Def_DetANN_DataStructure
import Definitions.hex_d9.hex_07.Def_DetANN_HPIMLayout
import Definitions.hex_85.hex_85.Def_DetANN_HPIMWF
import Definitions.hex_fe.hex_c4.Def_PNormRegLib_Reloc
import Definitions.hex_5f.hex_5d.Def_DetANN_HPIMPreBlocks
import Definitions.hex_40.hex_f6.Def_DetANN_HPIMBalProg
import Definitions.hex_03.hex_8d.Def_DetANN_Supplement_EvProg
import Definitions.hex_8c.hex_1e.Def_DetANN_Supplement_PreProg
import Definitions.hex_82.hex_18.Def_DetANN_SignChoice
import Definitions.hex_e5.hex_63.Def_DetANN_Supplement_PreDedup
import Definitions.hex_b4.hex_07.Def_DetANN_Supplement_BlockConstruction
import Definitions.hex_23.hex_23.Def_DetANN_BalancedBlocks
import Definitions.hex_1e.hex_05.Def_PNormRegLib_AddressBound
import Definitions.hex_0a.hex_d9.Def_PNormRegLib_Simulation
import Definitions.hex_7b.hex_b3.Def_DetANN_Sylvester
import Definitions.hex_6a.hex_42.Def_DetANN_SignedBlocks
import Definitions.hex_f3.hex_35.Def_DetANN_Construction
import Definitions.hex_1d.hex_6f.Def_DetANN_Thm11_Stored
import Definitions.hex_ec.hex_3d.Def_DetANN_Thm11_Split
import Definitions.hex_99.hex_b0.Def_DetANN_MGG
import Definitions.hex_71.hex_73.Def_DetANN_Multigraph
import Definitions.hex_b1.hex_94.Def_DetANN_Supplement_Greedy

namespace DetANN.HPIM
end DetANN.HPIM
namespace DetANN.HPIM.SegStep
end DetANN.HPIM.SegStep
namespace DetANN.HPIM.PP
end DetANN.HPIM.PP
namespace DetANN.Supplement.Thm32

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP

lemma pre_run_padded (q : ℚ) (k n : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin (2 ^ k)))
    (hP : Function.Injective P) (τ : ℝ) (hτ : 0 < τ) :
    ∃ t m, (run (pre q 0) (inputState P τ) detTape t).halted = true ∧
      ((run (pre q 0) (inputState P τ) detTape t).work : ℕ) = t ∧
      t ≤ preT n k (ddList (ptSeq P) n).length m (momentOrder (ddList (ptSeq P) n).length (2 ^ k)) ∧
      ((q : ℚ) : ℝ) * (momentOrder (ddList (ptSeq P) n).length (2 ^ k) : ℝ) ≤ 2 ^ m * (τ * τ) ∧
      (∀ m' : ℕ, m' < m →
        2 ^ m' * (τ * τ) < ((q : ℚ) : ℝ) * (momentOrder (ddList (ptSeq P) n).length (2 ^ k) : ℝ)) ∧
      (run (pre q 0) (inputState P τ) detTape t).integerMemory 0 = ((2 ^ m : ℕ) : ℤ) ∧
      (run (pre q 0) (inputState P τ) detTape t).integerMemory 1 = ((2 ^ k : ℕ) : ℤ) ∧
      SignsAt (run (pre q 0) (inputState P τ) detTape t).core.mem (2 ^ m) k
        (greedySigns (lemma62Expr (sylvester k) (2 ^ m) τ
          (momentOrder (ddList (ptSeq P) n).length (2 ^ k)) (ddList (ptSeq P) n).toFinset)
          (2 ^ m * 2 ^ k)) := by sorry

end DetANN.Supplement.Thm32
