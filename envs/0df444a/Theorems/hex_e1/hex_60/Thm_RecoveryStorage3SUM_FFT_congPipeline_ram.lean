-- Prove2me | Theorems.hex_e1.hex_60.Thm_RecoveryStorage3SUM_FFT_congPipeline_ram
-- name    : RecoveryStorage3SUM.FFT.congPipeline_ram
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:36:16.954902+00:00
-- url     : https://prove2.me/theorems/e160a106-b919-45d2-820b-63cdbc7a19ca
-- title:
--   The FFT pipeline runs on the word RAM in $O(n+p\log p)$ steps
-- statement:
--   Fix constants $H,\kappa$. There are a word width $w=b(\lfloor\log_2(n+2)\rfloor+1)$, a coin-free word-RAM program, and a constant $C$ with the following property. Let $p\ge1$ with $p\le H(n+2)^\kappa$, and let $A,B$ be lists of at most $n$ integers, each of absolute value at most $H(n+2)^\kappa$. Run the program on the memory holding
--
--   $$p,\ |A|,\ |B|,\ A,\ B$$
--
--   in cells $0,1,2,\dots$. On every coin sequence it halts within $\lceil C\,(n+p\log(p+1))\rceil$ steps. On halting, each cell $r<p$ holds the value at $r$ of the fixed-point FFT pipeline of the definition `RecoveryStorage3SUM_FFT`, with length bound $\max(|A|,|B|)$.
--
--   This is the machine half of Lemma 2.1. Histograms take $O(n)$ steps, the three transforms of length $L\le4p$ take $O(p\log p)$, and the twiddles cost polylogarithmically many steps. Together with the correctness of the pipeline, it yields Lemma 2.1.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, Lemma 2.1, p.6, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Mathlib
import Definitions.hex_e6.hex_93.Def_MatroidSensOracle_WordRAM
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Definitions.hex_4c.hex_c0.Def_RecoveryStorage3SUM_FFT

set_option autoImplicit false

namespace RecoveryStorage3SUM.FFT

open MatroidSensOracle RecoveryStorage3SUM.Adaptive in
theorem congPipeline_ram (H κ : ℕ) :
    ∃ (b : ℕ) (P : List Instr) (C : ℝ), 0 < b ∧ 0 < C ∧
      ∀ (n p : ℕ) (as bs : List ℤ), 1 ≤ p → (p : ℤ) ≤ (H : ℤ) * ((n : ℤ) + 2) ^ κ →
        as.length ≤ n → bs.length ≤ n →
        (∀ a ∈ as, PolyBounded H κ n a) → (∀ b' ∈ bs, PolyBounded H κ n b') →
        ∀ ω : Coins, ∃ m,
          exec P ω ⌈C * ((n : ℝ) + (p : ℝ) * Real.log ((p : ℝ) + 1))⌉₊ 0 0
              (loadWords (wordWidth b n)
                ((p : ℤ) :: (as.length : ℤ) :: (bs.length : ℤ) :: (as ++ bs))) = some m ∧
            ∀ r < p, (m (r : ℤ)).toNat = (congPipeline (max as.length bs.length) p as bs r).toNat := by sorry

end RecoveryStorage3SUM.FFT
